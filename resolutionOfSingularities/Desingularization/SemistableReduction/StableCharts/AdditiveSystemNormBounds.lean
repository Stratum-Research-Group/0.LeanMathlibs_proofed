import Desingularization.SemistableReduction.StableCharts.SmallSolutions
import Desingularization.SemistableReduction.StableCharts.NormalizedParameterNorm
import Desingularization.HenselianFunctions.PowerSumSmallSolution
import Desingularization.SemistableReduction.StableCharts.LocalizationAtCenterValuation
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

namespace NormalizedParameterBounds

theorem polynomial_sum_eq_sum_range {Ω : Type u} [Field Ω] (p D : ℕ) (c : Ω → Ω) (hc : c 0 = 0) (P : Polynomial Ω)
    (hP : P.natDegree ≤ D) (x : Ω) :
    (P.sum fun i z => c z * x ^ p ^ i) = ∑ i ∈ Finset.range (D + 1), c (P.coeff i) * x ^ p ^ i :=
  Polynomial.sum_over_range' P (fun n => by simp [hc]) _ (Nat.lt_succ_of_le hP)

theorem evalAdditiveSystem_eq_sum_add_sum {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (s s' : Fin e → Ω) : evalAdditiveSystem p ψ c s s' =
      ∑ j, (ψ (Sum.inl j)).sum (fun i z => c z * s j ^ p ^ i) +
        ∑ j, (ψ (Sum.inr j)).sum (fun i z => c z * s' j ^ p ^ i) := by
  unfold evalAdditiveSystem
  rw [Fintype.sum_sum_type]
  rfl

theorem norm_sum_sum_mul_pow_pow_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e p D : ℕ} (hp : 1 ≤ p)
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

end NormalizedParameterBounds

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

namespace NormalizedParameterBounds

theorem norm_le_one_of_isGaussTuple (hga : IsGaussTuple (normValuation Ω) K.val a 1) (i : Fin N) : ‖a i‖ ≤ 1 := by
  have h : normValuation Ω (a i) = 1 := by simpa using hga.1 i
  change ‖a i‖₊ = 1 at h
  have : ‖a i‖ = 1 := by rw [← coe_nnnorm, h]; rfl
  exact this.le

theorem norm_le_one_of_mem_productChartRing (hB : LargeField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTowerData p K a FF ℓA) :
    ∀ z ∈ productChartRing X.C₂ a, ‖z‖ ≤ 1 :=
  Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions.norm_le_one_of_mem_productChartRing hB (norm_le_one_of_isGaussTuple hga) X.C₂

theorem norm_le_one_of_mem_localHenselization (hB : LargeField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTowerData p K a FF ℓA) :
    ∀ z ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ a), ‖z‖ ≤ 1 := by
  have hB1 : ∀ f ∈ productChartRing X.C₂ a, normValuation Ω f ≤ 1 := fun f hf => by
    change ‖f‖₊ ≤ 1
    have := norm_le_one_of_mem_productChartRing hB hga X f hf
    exact_mod_cast this
  intro z hz
  obtain ⟨f₁, hf₁, hlt⟩ := LocalizationAtCenterValuation.exists_mem_localizationAtCenter_valuation_sub_lt_one hB1 hz
  have h1 : normValuation Ω f₁ ≤ 1 := LocalizationAtCenterValuation.valuation_le_one_of_mem_localizationAtCenter hB1 hf₁
  change ‖f₁‖₊ ≤ 1 at h1
  change ‖z - f₁‖₊ < 1 at hlt
  have h1' : ‖f₁‖ ≤ 1 := by exact_mod_cast h1
  have hlt' : ‖z - f₁‖ < 1 := by exact_mod_cast hlt
  have := IsUltrametricDist.norm_add_le_max (z - f₁) f₁
  rw [sub_add_cancel] at this
  exact this.trans (max_le hlt'.le h1')

theorem norm_normalizedParameter (Y : PushedEmbedding X) (j : Fin X.e) : ‖normalizedParameter Y j‖ = ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  rw [← coe_nnnorm, nnnorm_normalizedParameter_eq_inv_parameterNorm]

theorem one_le_inv_parameterNorm (Y : PushedEmbedding X) : (1 : ℝ) ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  have : (1 : ℝ≥0) ≤ Y.ru⁻¹ := (one_le_inv₀ Y.ru_pos).2 Y.ru_lt.le
  exact_mod_cast this

theorem nnnorm_le_inv_parameterNorm_of_norm_le (Y : PushedEmbedding X) {z : Ω} (h : ‖z‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ)) : ‖z‖₊ ≤ Y.ru⁻¹ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]; exact h

end NormalizedParameterBounds
end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
