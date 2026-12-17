import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightAndTrdeg

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.DimensionFormula

universe u

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem le_height_of_isMaximal_mvPolynomial (k : Type u) [Field k] :
    ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) k)), m.IsMaximal → (s : ℕ∞) ≤ m.height
  | 0, m, _ => by simp
  | s + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv k s).toRingEquiv
    set M := m.map e
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hMh : M.height = m.height := RingEquiv.height_map e m
    set p := M.under (MvPolynomial (Fin s) k)
    have hp : p.IsMaximal := by
      have := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
      simpa [p, Ideal.under_def, Polynomial.algebraMap_eq] using this
    have : M.LiesOver p := Ideal.over_under (A := MvPolynomial (Fin s) k) M
    have h1 := Polynomial.height_eq_height_add_one p M
    have h2 := le_height_of_isMaximal_mvPolynomial k s p hp
    rw [← hMh, h1]
    push_cast
    exact add_le_add h2 le_rfl

theorem height_of_isMaximal_mvPolynomial (k : Type u) [Field k] (s : ℕ)
    (m : Ideal (MvPolynomial (Fin s) k)) [hm : m.IsMaximal] : m.height = s := by
  refine le_antisymm ?_ (le_height_of_isMaximal_mvPolynomial k s m hm)
  have := Ideal.height_le_ringKrullDim_of_ne_top (I := m) hm.ne_top
  rw [ringKrullDim_mvPolynomial_fin] at this
  exact_mod_cast this

theorem exists_ringKrullDim_eq_trdeg (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ s : ℕ, ringKrullDim A = s ∧ Algebra.trdeg k A = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  refine ⟨s, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) A, ringKrullDim_mvPolynomial_fin]
  · rw [trdeg_eq_of_isIntegral k (MvPolynomial (Fin s) k) A, trdeg_mvPolynomial_fin]

theorem ringKrullDim_le_quotient_add_one_of_isIntegral_mvPolynomial (k : Type u) [Field k] (s : ℕ) (A : Type u) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Algebra (MvPolynomial (Fin s) k) A]
    [FaithfulSMul (MvPolynomial (Fin s) k) A] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (q1 : Ideal A) [q1.IsPrime] (h1 : q1.height = 1) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ q1) + 1 := by
  set B := MvPolynomial (Fin s) k
  rw [ringKrullDim_eq_of_isIntegral B A, ringKrullDim_mvPolynomial_fin]
  set p1 := q1.under B
  have hq1 : q1 ≠ ⊥ := Ideal.ne_bot_of_height_eq_one h1
  have hp1 : p1 ≠ ⊥ := fun h => hq1 (Ideal.IsIntegral.eq_bot_of_comap_eq_bot (R := B) h)
  have hle : p1.height ≤ 1 := by
    rw [← h1, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p1 q1]
    exact le_self_add
  have hge : 1 ≤ p1.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hp1
  have hp1h : p1.height = 1 := le_antisymm hle hge
  obtain ⟨f, hf, hfp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p1.IsPrime) hp1
  have hspan : p1 = Ideal.span {f} := Ideal.eq_span_singleton_of_height_eq_one hp1h hf hfp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p1 Ideal.IsPrime.ne_top'
  have hmh : m.height = s := height_of_isMaximal_mvPolynomial k s m
  have hK := height_le_ringKrullDim_quotient_add_spanFinrank (R := B) (p := m) hpm
  have hsf : p1.spanFinrank ≤ 1 := by
    rw [hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton f)).trans (by simp)
  have hdim : ringKrullDim (B ⧸ p1) ≤ ringKrullDim (A ⧸ q1) :=
    (ringKrullDim_eq_of_isIntegral (B ⧸ p1) (A ⧸ q1)).ge
  rw [hmh] at hK
  have hsf' : ((p1.spanFinrank : ℕ) : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hsf
  calc ((s : ℕ) : WithBot ℕ∞) = (((s : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ ringKrullDim (B ⧸ p1) + ((p1.spanFinrank : ℕ) : WithBot ℕ∞) := hK
    _ ≤ ringKrullDim (A ⧸ q1) + 1 := add_le_add hdim hsf'

theorem ringKrullDim_le_quotient_add_one_of_height_eq_one (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (q1 : Ideal A) [q1.IsPrime] (h1 : q1.height = 1) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ q1) + 1 := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ringKrullDim_le_quotient_add_one_of_isIntegral_mvPolynomial k s A q1 h1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.DimensionFormula
