import Desingularization.LogResolution.StableChartRefinement.GenericSolutionPredicates
import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
import Desingularization.HenselianFunctions.PowerSumSmallSolution
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace SolutionNorms

theorem polynomial_sum_eq_sum_range {Ω : Type u} [Field Ω] (p D : ℕ) (c : Ω → Ω) (hc : c 0 = 0) (P : Polynomial Ω)
    (hP : P.natDegree ≤ D) (x : Ω) :
    (P.sum fun i z => c z * x ^ p ^ i) = ∑ i ∈ Finset.range (D + 1), c (P.coeff i) * x ^ p ^ i :=
  Polynomial.sum_over_range' P (fun n => by simp [hc]) _ (Nat.lt_succ_of_le hP)

theorem additiveSystemValue_eq_sum {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (s s' : Fin e → Ω) : additiveSystemValue p ψ c s s' =
      ∑ j, (ψ (Sum.inl j)).sum (fun i z => c z * s j ^ p ^ i) +
        ∑ j, (ψ (Sum.inr j)).sum (fun i z => c z * s' j ^ p ^ i) := by
  unfold additiveSystemValue
  rw [Fintype.sum_sum_type]
  rfl

theorem norm_sum_mul_pow_pow_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e p D : ℕ} (hp : 1 ≤ p)
    (c : Fin e → ℕ → Ω) (y : Fin e → Ω) (R : ℝ) (hR : 1 ≤ R) (hc : ∀ j i, ‖c j i‖ ≤ 1)
    (hy : ∀ j, ‖y j‖ ≤ R) :
    ‖∑ j, ∑ i ∈ Finset.range (D + 1), c j i * y j ^ p ^ i‖ ≤ R ^ p ^ D := by
  have h0 : 0 ≤ R ^ p ^ D := pow_nonneg (le_trans zero_le_one hR) _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [norm_mul, norm_pow]
  calc ‖c j i‖ * ‖y j‖ ^ p ^ i ≤ 1 * R ^ p ^ i :=
        mul_le_mul (hc j i) (pow_le_pow_left₀ (norm_nonneg _) (hy j) _) (by positivity) zero_le_one
    _ ≤ R ^ p ^ D := by
        rw [one_mul]
        exact pow_le_pow_right₀ hR (Nat.pow_le_pow_right hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

end SolutionNorms

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

namespace SolutionNorms

theorem norm_le_one_of_isGaussTuple (hga : IsGaussTuple (normValuation Ω) K.val a 1) (i : Fin N) : ‖a i‖ ≤ 1 := by
  have h : normValuation Ω (a i) = 1 := by simpa using hga.1 i
  change ‖a i‖₊ = 1 at h
  have : ‖a i‖ = 1 := by rw [← coe_nnnorm, h]; rfl
  exact this.le

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) :
    ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, ‖z‖ ≤ 1 :=
  Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.norm_le_one_of_mem_centerSubalgebraAdjoin hB (norm_le_one_of_isGaussTuple hga) X.C₂

theorem norm_le_one_of_mem_localHenselization [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) :
    ∀ z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a), ‖z‖ ≤ 1 := fun _ hz => (NormValuationCompleteness.norm_le_one_and_exists_close_of_mem_localHenselization (norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X) hz).1

theorem norm_normalizedParameter (Y : PushedValuation X) (j : Fin X.e) : ‖normalizedParameter Y j‖ = ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  rw [← coe_nnnorm, nnnorm_normalizedParameter_eq]

theorem one_le_gaussRadius_inv (Y : PushedValuation X) : (1 : ℝ) ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  have : (1 : ℝ≥0) ≤ Y.ru⁻¹ := (one_le_inv₀ Y.ru_pos).2 Y.ru_lt.le
  exact_mod_cast this

theorem nnnorm_le_of_norm_le (Y : PushedValuation X) {z : Ω} (h : ‖z‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ)) : ‖z‖₊ ≤ Y.ru⁻¹ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]; exact h

end SolutionNorms
end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
