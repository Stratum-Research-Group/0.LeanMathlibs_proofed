import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.FiltrationRees

universe u

noncomputable section

namespace LargeCharacteristic

open BlowUp

variable {R : Type u} [CommRing R] {r : ℕ}

private def stagePowerSpan {m : ℕ} (l : Fin m → Fin r → ℤ) (a : Fin m → R) (L : Fin r → ℤ) :
    Submodule R R :=
  Submodule.span R {y | ∃ b : Fin m → ℕ, ∑ i, b i • l i = L ∧ y = ∏ i, a i ^ b i}

private theorem stagePowerSpan_mul {m : ℕ} (l : Fin m → Fin r → ℤ) (a : Fin m → R)
    {L₁ L₂ : Fin r → ℤ} {u v : R} (hu : u ∈ stagePowerSpan l a L₁)
    (hv : v ∈ stagePowerSpan l a L₂) : u * v ∈ stagePowerSpan l a (L₁ + L₂) := by
  have := Submodule.mul_mem_mul hu hv
  rw [stagePowerSpan, stagePowerSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨y, ⟨b, hb, rfl⟩, z, ⟨b', hb', rfl⟩, rfl⟩
  refine ⟨b + b', ?_, ?_⟩
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hb, hb']
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem stagePower_coeff_span (st : AffineStage R r) (hS1 : st.S1) :
    ∃ (m : ℕ) (l : Fin m → Fin r → ℤ) (a : Fin m → R), (∀ i, a i ∈ st.J (l i)) ∧
      ∀ (L : Fin r → ℤ) (x : R), x ∈ st.J L → x ∈ stagePowerSpan l a L := by
  classical
  obtain ⟨T, hT⟩ := hS1
  let P := T.sigma fun t => t.coeff.support
  let e := P.equivFin
  let l : Fin P.card → Fin r → ℤ := fun i => (e.symm i).1.2
  let a : Fin P.card → R := fun i => (e.symm i).1.1.coeff (e.symm i).1.2
  have hTsub : ∀ t ∈ T, t ∈ st.algebra := fun t ht => hT ▸ Algebra.subset_adjoin ht
  refine ⟨P.card, l, a, fun i => ?_, fun L x hx => ?_⟩
  · have hi := (e.symm i).2
    exact hTsub _ (Finset.mem_sigma.mp hi).1 _
  · have hmem : Laurent.monomial L x ∈ Algebra.adjoin R (T : Set (Laurent R r)) := by
      rw [hT]
      intro m
      simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hx
      · exact Ideal.zero_mem _
    have key : ∀ z ∈ Algebra.adjoin R (T : Set (Laurent R r)),
        ∀ L, z.coeff L ∈ stagePowerSpan l a L := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem t ht =>
        intro L
        by_cases hL : L ∈ t.coeff.support
        · have hp : (⟨t, L⟩ : Σ _ : Laurent R r, Fin r → ℤ) ∈ P :=
            Finset.mem_sigma.mpr ⟨ht, hL⟩
          let i := e ⟨_, hp⟩
          have hei : (e.symm i).1 = ⟨t, L⟩ := by simp [i]
          refine Submodule.subset_span ⟨Pi.single i 1, ?_, ?_⟩
          · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
            simp [l, hei]
          · simp [a, hei, Pi.single_apply]
        · rw [Finsupp.notMem_support_iff.mp hL]
          exact zero_mem _
      | algebraMap s =>
        intro L
        rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · subst h
          have : s = s • ∏ i, a i ^ (0 : Fin P.card → ℕ) i := by simp
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
        · exact zero_mem _
      | add z w _ _ hz hw =>
        intro L
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_mem (hz L) (hw L)
      | mul z w _ _ hz hw =>
        intro L
        rw [AddMonoidAlgebra.coeff_mul]
        refine Submodule.finsuppSum_mem _ _ _ _ fun L₁ _ => Submodule.finsuppSum_mem _ _ _ _ fun L₂ _ => ?_
        split_ifs with h
        · rw [← h]
          exact stagePowerSpan_mul l a (hz L₁) (hw L₂)
        · exact zero_mem _
    have := key _ hmem L
    simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using this

private theorem stagePower_prod_mem (st : AffineStage R r) {m : ℕ} (l : Fin m → Fin r → ℤ)
    (a : Fin m → R) (ha : ∀ i, a i ∈ st.J (l i)) (b : Fin m → ℕ) :
    ∏ i, a i ^ b i ∈ st.J (∑ i, b i • l i) := by
  classical
  have key : ∀ s : Finset (Fin m), ∏ i ∈ s, a i ^ b i ∈ st.J (∑ i ∈ s, b i • l i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, st.J_eq_top 0 le_rfl]
      trivial
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine st.J_mul _ _ (Ideal.mul_mem_mul ?_ ih)
      clear ih hj
      induction b j with
      | zero =>
        rw [pow_zero, zero_smul, st.J_eq_top 0 le_rfl]
        trivial
      | succ n ihn =>
        rw [pow_succ, succ_nsmul]
        exact st.J_mul _ _ (Ideal.mul_mem_mul ihn (ha j))
  exact key Finset.univ

theorem stagePower_fg (st : AffineStage R r) (hS1 : st.S1) :
    (filtrationRees (fun n : ℕ => st.J (n • st.lam)) (st.J_eq_top _ (by simp))
      (fun i j => by rw [add_smul]; exact st.J_mul _ _)).FG := by
  classical
  obtain ⟨m, l, a, ha, hspan⟩ := stagePower_coeff_span st hS1
  let f : (Fin (m + 1) → ℕ) →+ (Fin r → ℤ) :=
    { toFun := fun v => ∑ i : Fin m, v i.castSucc • l i
      map_zero' := by simp
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib] }
  let g : (Fin (m + 1) → ℕ) →+ (Fin r → ℤ) :=
    { toFun := fun v => v (Fin.last m) • st.lam
      map_zero' := by simp
      map_add' := fun v w => by simp [add_smul] }
  obtain ⟨G, hG, -⟩ := (AddSubmonoid.fg_eqLocusM f g).exists_minimal_closure_eq
  let mon : (Fin (m + 1) → ℕ) → Polynomial R := fun v =>
    Polynomial.monomial (v (Fin.last m)) (∏ i : Fin m, a i ^ v i.castSucc)
  let FR := filtrationRees (fun n : ℕ => st.J (n • st.lam)) (st.J_eq_top _ (by simp))
    (fun i j => by rw [add_smul]; exact st.J_mul _ _)
  have hmonE : ∀ v ∈ f.eqLocusM g, mon v ∈ FR := by
    intro v hv
    have hv' : ∑ i : Fin m, v i.castSucc • l i = v (Fin.last m) • st.lam := hv
    refine filtrationRees_monomial_mem _ _ _ ?_
    have := stagePower_prod_mem st l a ha (fun i => v i.castSucc)
    rw [hv'] at this
    exact this
  have hmon_add : ∀ v w, mon (v + w) = mon v * mon w := by
    intro v w
    simp only [mon, Pi.add_apply, Polynomial.monomial_mul_monomial, pow_add,
      Finset.prod_mul_distrib]
  have hmon_zero : mon 0 = 1 := by simp [mon]
  refine ⟨G.image mon, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro p hp
    obtain ⟨v, hvG, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hmonE v (hG ▸ AddSubmonoid.subset_closure hvG)
  · have hclos : ∀ v ∈ f.eqLocusM g, mon v ∈ Algebra.adjoin R ((G.image mon : Finset _) : Set _) := by
      intro v hv
      rw [← hG] at hv
      induction hv using AddSubmonoid.closure_induction with
      | mem v hv => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
      | zero => rw [hmon_zero]; exact one_mem _
      | add v w _ _ hv hw => rw [hmon_add]; exact mul_mem hv hw
    intro p hp
    have hp' : p = ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n) := p.as_sum_support
    rw [hp']
    refine Subalgebra.sum_mem _ fun n _ => ?_
    have hc : p.coeff n ∈ stagePowerSpan l a (n • st.lam) := hspan _ _ (hp n)
    refine Submodule.span_induction (p := fun y _ => Polynomial.monomial n y ∈
      Algebra.adjoin R ((G.image mon : Finset _) : Set (Polynomial R))) ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨b, hb, rfl⟩
      let v : Fin (m + 1) → ℕ := Fin.snoc b n
      have hv : v ∈ f.eqLocusM g := by
        change ∑ i : Fin m, v i.castSucc • l i = v (Fin.last m) • st.lam
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
        exact hb
      have := hclos v hv
      simpa [mon, v, Fin.snoc_castSucc, Fin.snoc_last] using this
    · simp
    · intro y z _ _ hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro s y _ hy
      rw [map_smul]
      exact Subalgebra.smul_mem _ hy s

end LargeCharacteristic
