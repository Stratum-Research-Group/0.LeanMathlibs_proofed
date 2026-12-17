import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TeichmullerLiftHom
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisor
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem isUltrametricSubmulSeminorm_gaussNorm (h : DivisionHypotheses v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) : IsUltrametricSubmulSeminorm (fun a : A => Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (a : K)) where
  zero := by simp only [ZeroMemClass.coe_zero]; exact gaussNorm_zero r
  add a b := by
    simp only [Subalgebra.coe_add]; rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_add]
    exact gaussNorm_add_le_max ((h.conv _ a.2).mono hr) ((h.conv _ b.2).mono hr)
  neg a := by simp only [NegMemClass.coe_neg]; exact gaussNorm_neg r _
  mul a b := by
    simp only [Subalgebra.coe_mul]; rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_mul]
    exact gaussNorm_mul_le ((h.conv _ a.2).mono hr) ((h.conv _ b.2).mono hr)
  one := by
    simp only [OneMemClass.coe_one]; rw [gaussNorm_of_isIndexZero h.const hr isIndexZero_one, map_one]

open Classical in
noncomputable def residueLift (h : DivisionHypotheses v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : A :=
  if hy : y = 0 then 0 else if y = 1 then 1 else (exists_isIndexZero_mk_eq h y hy).choose

theorem residueLift_zero (h : DivisionHypotheses v θ ρ A W) : residueLift h 0 = 0 := by simp [residueLift]

theorem one_ne_zero_quotient_residueZeroIdeal (h : DivisionHypotheses v θ ρ A W) : (1 : A ⧸ residueZeroIdeal h) ≠ 0 := by
  intro h1
  have h2 := (mk_eq_zero_iff_residueSeminorm_eq_zero h 1).1 (by rw [map_one]; exact h1)
  rw [OneMemClass.coe_one, residueSeminorm_of_isIndexZero h A.one_mem isIndexZero_one, map_one] at h2
  exact one_ne_zero h2

theorem residueLift_one (h : DivisionHypotheses v θ ρ A W) : residueLift h 1 = 1 := by simp [residueLift, one_ne_zero_quotient_residueZeroIdeal h]

theorem mk_residueLift_and_isIndexZero (h : DivisionHypotheses v θ ρ A W) (y : A ⧸ residueZeroIdeal h) :
    Ideal.Quotient.mk (residueZeroIdeal h) (residueLift h y) = y ∧ (y ≠ 0 → IsIndexZero v θ ρ (residueLift h y : K)) := by
  unfold residueLift
  by_cases hy : y = 0
  · simp [hy]
  by_cases h1 : y = 1
  · subst h1; simp [one_ne_zero_quotient_residueZeroIdeal h, isIndexZero_one]
  simp only [hy, h1, dif_neg, if_false, not_false_eq_true]
  exact ⟨(exists_isIndexZero_mk_eq h y hy).choose_spec.2, fun _ => (exists_isIndexZero_mk_eq h y hy).choose_spec.1⟩

theorem apply_residueLift_eq_residueValuation (h : DivisionHypotheses v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : v (residueLift h y : K) = residueValuation h y := by
  by_cases hy : y = 0
  · rw [hy, residueLift_zero, map_zero]; simp
  obtain ⟨h1, h2⟩ := mk_residueLift_and_isIndexZero h y
  conv_rhs => rw [← h1]
  rw [residueValuation_mk, residueSeminorm_of_isIndexZero h (residueLift h y).2 (h2 hy)]

theorem gaussNorm_residueLift (h : DivisionHypotheses v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) (y : A ⧸ residueZeroIdeal h) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (residueLift h y : K) = residueValuation h y := by
  by_cases hy : y = 0
  · rw [hy, residueLift_zero, map_zero]; simpa using gaussNorm_zero r
  rw [gaussNorm_of_isIndexZero h.const hr ((mk_residueLift_and_isIndexZero h y).2 hy), apply_residueLift_eq_residueValuation]

theorem residueSeminorm_le_gaussNorm (h : DivisionHypotheses v θ ρ A W) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ) (hW : v W < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r W)
    {g : K} (hg : g ∈ A) : residueSeminorm v θ ρ A W g ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r g := by
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h hg with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0]; exact zero_le
  rw [residueSeminorm_add_mul_of_isIndexZero h hγA hγ hx]
  exact valuation_le_gaussNorm_add_mul_of_isIndexZero h.const hr0 hr (fun g hg => (h.conv g hg).mono hr) h.WA hW hγA hγ hx

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
