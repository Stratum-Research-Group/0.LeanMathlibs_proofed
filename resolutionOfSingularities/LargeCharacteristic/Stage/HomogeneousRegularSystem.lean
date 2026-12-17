import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.CotangentClasses

noncomputable section

namespace LargeCharacteristic

namespace HomogeneousRegularSystem

open IsLocalRing

variable {R : Type*} [CommRing R] {r : ℕ}

open Classical in
theorem exists_system (st : AffineStage R r) [IsNoetherianRing st.algebra]
    (q : Ideal st.algebra) [q.IsPrime] (hq : IsHomogeneousIdealOf q)
    (hreg : IsRegularLocalRing (Localization.AtPrime q))
    (hind : ∀ a : Fin r → Localization.AtPrime q,
      (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
          a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2 →
      ∀ j, st.tauElem j ∈ q → a j ∈ maximalIdeal (Localization.AtPrime q)) :
    ∃ (e : ℕ) (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ) (ι : ∀ j, st.tauElem j ∈ q → Fin e),
      (∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i) ∧ t i ∈ q) ∧
      Ideal.span (Set.range fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) =
        maximalIdeal (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) = ((e : ℕ∞) : WithBot ℕ∞) ∧
      (∀ j (hj : st.tauElem j ∈ q), t (ι j hj) = st.tauElem j) ∧
      ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ q) (h₂ : st.tauElem j₂ ∈ q), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂ := by
  classical
  let H : Set (Localization.AtPrime q) := {a | ∃ h : st.algebra, h ∈ q ∧
    (h : Laurent R r).IsHomogeneous ∧ algebraMap st.algebra (Localization.AtPrime q) h = a}
  have hHspan : Ideal.span H = maximalIdeal (Localization.AtPrime q) :=
    span_homogeneous_eq_maximalIdeal st.algebra_isGraded q hq
  have hHm : H ⊆ maximalIdeal (Localization.AtPrime q) := fun a ha =>
    hHspan ▸ Ideal.subset_span ha
  have hTspan : Submodule.span (ResidueField (Localization.AtPrime q)) (cotClass '' H) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal _) x
    rw [← cotClass_of_mem hy, cotClass_mem_span_iff hHm hy, hHspan]
    exact le_sup_left (a := maximalIdeal (Localization.AtPrime q)) hy
  have hτm : ∀ j, st.tauElem j ∈ q →
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        maximalIdeal (Localization.AtPrime q) := fun j hj =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 hj
  have hτH : ∀ j, st.tauElem j ∈ q →
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈ H := fun j hj =>
    ⟨st.tauElem j, hj, ⟨_, Laurent.monomial_isHomogeneousOfDegree _ _⟩, rfl⟩
  let f : {j // st.tauElem j ∈ q} → CotangentSpace (Localization.AtPrime q) := fun j =>
    cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1))
  have hf : LinearIndependent (ResidueField (Localization.AtPrime q)) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    choose a ha using fun j => residue_surjective (R := Localization.AtPrime q) (g j)
    let a' : Fin r → Localization.AtPrime q := fun j =>
      if h : st.tauElem j ∈ q then a ⟨j, h⟩ else 0
    have hsum : (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
        a' j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
          maximalIdeal (Localization.AtPrime q) ^ 2 := by
      rw [← cotClass_eq_zero_iff (Ideal.sum_mem _ fun j hj =>
          Ideal.mul_mem_left _ _ (hτm j (Finset.mem_filter.1 hj).2)),
        cotClass_sum _ _ _ fun j hj => hτm j (Finset.mem_filter.1 hj).2,
        Finset.sum_subtype (Finset.univ.filter (fun j => st.tauElem j ∈ q))
          (p := fun j => st.tauElem j ∈ q) (fun x => by simp)]
      rw [← hg]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [a', dif_pos x.2, ha]
      rfl
    have h1 := hind a' hsum j.1 j.2
    simp only [a', dif_pos j.2] at h1
    rw [← ha j]
    exact (residue_eq_zero_iff _).2 h1
  have hs : LinearIndepOn (ResidueField (Localization.AtPrime q)) id (Set.range f) :=
    (linearIndepOn_id_range_iff hf.injective).2 hf
  have hst : Set.range f ⊆ cotClass '' H := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, hτH j.1 j.2, rfl⟩
  obtain ⟨b, hbt, hsb, htb, hbli⟩ := exists_linearIndepOn_extension hs hst
  simp only [Set.image_id] at htb
  have hbspan : ⊤ ≤ Submodule.span (ResidueField (Localization.AtPrime q))
      (Set.range (Subtype.val : b → CotangentSpace (Localization.AtPrime q))) := by
    rw [Subtype.range_coe, ← hTspan]
    exact Submodule.span_le.2 htb
  let bas := Module.Basis.mk (v := (Subtype.val : b → CotangentSpace (Localization.AtPrime q))) hbli hbspan
  have : Finite b := Module.Finite.finite_basis bas
  let _ : Fintype b := Fintype.ofFinite b
  let eqv := Fintype.equivFin b
  have hx' : ∀ x : b, ∃ h : st.algebra, h ∈ q ∧ (h : Laurent R r).IsHomogeneous ∧
      cotClass (algebraMap st.algebra (Localization.AtPrime q) h) = x ∧
      ∀ j : {j // st.tauElem j ∈ q}, f j = x → h = st.tauElem j.1 := by
    intro x
    by_cases hx : ∃ j, f j = x
    · obtain ⟨j, hj⟩ := hx
      refine ⟨st.tauElem j.1, j.2, ⟨_, Laurent.monomial_isHomogeneousOfDegree _ _⟩, hj,
        fun j' hj' => ?_⟩
      rw [hf.injective (hj'.trans hj.symm)]
    · obtain ⟨y, ⟨h, hhq, hhom, rfl⟩, hy⟩ := hbt x.2
      exact ⟨h, hhq, hhom, hy, fun j hj => absurd ⟨j, hj⟩ hx⟩
  choose pk hpkq hpkhom hpkcl hpkτ using hx'
  choose dd hdd using hpkhom
  refine ⟨Fintype.card b, fun i => pk (eqv.symm i), fun i => dd (eqv.symm i),
    fun j hj => eqv ⟨f ⟨j, hj⟩, hsb (Set.mem_range_self _)⟩, fun i => ⟨hdd _, hpkq _⟩, ?_, ?_,
    fun j hj => ?_, fun j₁ j₂ h₁ h₂ h => ?_⟩
  · refine span_eq_maximalIdeal_of_cotClass ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hpkq _)
    · rw [eq_top_iff]
      refine hbspan.trans (Submodule.span_mono ?_)
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨eqv x, rfl⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hpkcl x
  · have h1 := ((IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime q)).1 hreg).symm
    rw [h1, Module.finrank_eq_card_basis bas]
    rfl
  · simp only [Equiv.symm_apply_apply]
    exact hpkτ _ ⟨j, hj⟩ rfl
  · have h2 := congrArg Subtype.val (eqv.injective h)
    have h3 := hf.injective h2
    exact congrArg Subtype.val h3

end HomogeneousRegularSystem

end LargeCharacteristic

end
