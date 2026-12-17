import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.CoefficientFieldOfFFinite
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [hp : Fact p.Prime]

theorem isThick_of_isPBasis_of_derivation_bounded {K : Type u} [Field K] [CharP K p] (v : Valuation K ℝ≥0) {D : ℕ} {t : Fin D → K}
    (ht : ThickLocalUniformization.IsPBasis p t) (hb : ∀ d : Derivation ℤ K K, ∃ C : ℝ≥0, ∀ y, v (d y) ≤ C * v y) :
    ThickLocalUniformization.IsThick p v := by
  refine ThickLocalUniformization.FrobeniusComponents.isThick_of_boundedMultipliers_natCast ht fun i => ?_
  obtain ⟨d, hd⟩ := ThickLocalUniformization.FrobeniusComponents.exists_derivation_frobeniusEval_pderiv ht i
  obtain ⟨C, hC⟩ := hb d
  refine ⟨v (t i) * C, fun a => ?_⟩
  obtain ⟨g, hg⟩ := ThickLocalUniformization.FrobeniusComponents.frobeniusEval_surjective ht (ThickLocalUniformization.FrobeniusComponents.ofComponents p t a)
  obtain ⟨a', ha, ha'⟩ := ThickLocalUniformization.FrobeniusComponents.exists_frobeniusEval_eq_ofComponents_and_pderiv (p := p) t g
  have e : a' = a := ThickLocalUniformization.FrobeniusComponents.ofComponents_injective ht (ha.symm.trans hg)
  subst e
  rw [← ha' i, ← hd g, hg, map_mul, mul_assoc]
  exact mul_le_mul' le_rfl (hC _)

variable {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
  {κ : Type u} [Field κ] [Algebra κ K] {A : Subalgebra κ K} {W : K}

noncomputable def residueRingHom (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W) :
    A →+* subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) :=
  (Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))).comp ((A.val : A →+* K).codRestrict (subalgebraOfSubring p A.toSubring) fun a => a.2)

theorem residueRingHom_surjective (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W) :
    Function.Surjective (residueRingHom hS hDv) := by
  intro y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨⟨g.1, g.2⟩, rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem derivation_bounded_residueValuation (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W)
    (hD : HasBoundedDualDerivations v θ ρ A) :
    letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)
    ∀ D : Derivation ℤ (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)),
      ∃ C : ℝ≥0, ∀ y, residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) (D y) ≤ C * residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) y := by
  let h := weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv
  letI := fieldQuotient h
  obtain ⟨-, -, n, τ, d, C, hK, hd⟩ := hD
  intro D
  letI : Algebra A (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) := (residueRingHom hS hDv).toAlgebra
  let D' : Derivation ℤ A (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) := D.compAlgebraMap A
  have key : ∀ g : A, D (residueRingHom hS hDv g) = ∑ j, residueRingHom hS hDv (d j g) * D (residueRingHom hS hDv (τ j)) := by
    intro g
    have h1 : D'.liftKaehlerDifferential (KaehlerDifferential.D ℤ A g) = D' g :=
      D'.liftKaehlerDifferential_comp_D g
    rw [hK g, map_sum] at h1
    rw [← show D' g = D (residueRingHom hS hDv g) from rfl, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Algebra.smul_def, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  refine ⟨C * ∑ j, residueValuation h (D (residueRingHom hS hDv (τ j))), fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero]; exact zero_le
  obtain ⟨γ, hγ, rfl⟩ := exists_isIndexZero_mk_eq h y hy
  have e : Ideal.Quotient.mk (residueZeroIdeal h) γ = residueRingHom hS hDv ⟨γ.1, γ.2⟩ := rfl
  rw [e, key, ← e, residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h γ.2 hγ]
  refine (residueValuation h).map_sum_le fun j _ => ?_
  rw [map_mul]
  have e2 : residueValuation h (residueRingHom hS hDv (d j ⟨γ.1, γ.2⟩)) ≤ C * v γ := by
    have e3 : residueRingHom hS hDv (d j ⟨γ.1, γ.2⟩) = Ideal.Quotient.mk (residueZeroIdeal h)
        (⟨((d j ⟨γ.1, γ.2⟩ : A) : K), (d j ⟨γ.1, γ.2⟩).2⟩ : subalgebraOfSubring p A.toSubring) := rfl
    rw [e3, residueValuation_mk]
    refine residueSeminorm_apply_le_gaussNorm.trans ((hd j _).trans (le_of_eq ?_))
    congr 1
    exact gaussNorm_eq_valuation_of_isIndexZero h.const le_rfl hγ
  calc residueValuation h (residueRingHom hS hDv (d j ⟨γ.1, γ.2⟩)) * residueValuation h (D (residueRingHom hS hDv (τ j)))
      ≤ (C * v γ) * ∑ j, residueValuation h (D (residueRingHom hS hDv (τ j))) :=
        mul_le_mul' e2 (Finset.single_le_sum (f := fun j => residueValuation h (D (residueRingHom hS hDv (τ j))))
            (fun _ _ => zero_le) (Finset.mem_univ j))
    _ = C * (∑ j, residueValuation h (D (residueRingHom hS hDv (τ j)))) * v γ := by ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
