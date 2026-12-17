import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.AbhyankarInequalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.ValuationLEIdealLength

open scoped NNReal

namespace Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality

theorem abhyankarInequality : AbhyankarInequality := by
  intro R _ _ _ _ K _ _ _ v h1 h2 ι _ x hind
  classical
  let u : Valuation R ℝ≥0 := v.comap (algebraMap R K)
  have hu : ∀ r, u r ≤ 1 := h1
  have hu0 : ∀ r : R, r ≠ 0 → u r ≠ 0 := fun r hr => by
    change v (algebraMap R K r) ≠ 0
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  obtain ⟨s, hsm, hscard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (IsLocalRing.maximalIdeal R)
  have hsle : Ideal.span (s : Set R) ≤ IsLocalRing.maximalIdeal R := hsm.1.2
  have hs : ∀ y ∈ s, u y < 1 := fun y hy => h2 y (hsle (Ideal.subset_span hy))
  have hfin : Module.length R (R ⧸ Ideal.span (s : Set R)) ≠ ⊤ := by
    have := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hsm
    rw [Module.length_eq_of_surjective (S := R) (R := R ⧸ Ideal.span (s : Set R))
      (M := R ⧸ Ideal.span (s : Set R)) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  have hdim : ringKrullDim R = ((s.card : ℕ∞) : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hscard]
  suffices h : Fintype.card ι ≤ s.card by
    rw [hdim]; exact_mod_cast h
  choose a b hb hab using fun i => IsFractionRing.div_surjective (A := R) (x i : K)
  have ha0 : ∀ i, a i ≠ 0 := fun i h => by
    have := hab i
    rw [h, map_zero, zero_div] at this
    exact (x i).ne_zero this.symm
  have hb0 : ∀ i, b i ≠ 0 := fun i => nonZeroDivisors.ne_zero (hb i)
  let z : ι ⊕ ι → R := Sum.elim a b
  have hz0 : ∀ j, z j ≠ 0 := by
    rintro (i | i)
    · exact ha0 i
    · exact hb0 i
  let f : ι ⊕ ι → ℝ := fun j => Real.log (u (z j) : ℝ)
  have hmem : ∀ i, Real.log (v (x i : K) : ℝ) ∈ Submodule.span ℚ (Set.range f) := by
    intro i
    have e : Real.log (v (x i : K) : ℝ) = f (Sum.inl i) - f (Sum.inr i) := by
      rw [← hab i, map_div₀, NNReal.coe_div, Real.log_div]
      · rfl
      · exact_mod_cast hu0 _ (ha0 i)
      · exact_mod_cast hu0 _ (hb0 i)
    rw [e]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℚ (Set.range f)
  have hBfin : B.Finite := (Set.finite_range f).subset hBsub
  letI : Fintype B := hBfin.fintype
  have : Module.Finite ℚ (Submodule.span ℚ B) := FiniteDimensional.span_of_finite ℚ hBfin
  have hcard1 : Fintype.card ι ≤ Fintype.card B := by
    have hmem' : ∀ i, Real.log (v (x i : K) : ℝ) ∈ Submodule.span ℚ B := fun i =>
      hBspan ▸ hmem i
    let g : ι → Submodule.span ℚ B := fun i => ⟨_, hmem' i⟩
    have hg : LinearIndependent ℚ g := LinearIndependent.of_comp (Submodule.span ℚ B).subtype hind
    have := hg.fintype_card_le_finrank
    rwa [finrank_span_set_eq_card hBind, Set.toFinset_card] at this
  have hpick : ∀ t : B, ∃ j, f j = t := fun t => hBsub t.2
  choose J hJ using hpick
  let y : B → R := fun t => z (J t)
  have hy : (fun t => Real.log (u (y t) : ℝ)) = fun t : B => (t : ℝ) := funext hJ
  have hCardLe := card_le_card_of_linearIndependent_log u hu s hs hfin y (fun t => hu0 _ (hz0 _))
    (by rw [hy]; exact hBind)
  exact hcard1.trans hCardLe

end Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality
