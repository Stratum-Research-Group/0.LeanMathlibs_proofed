import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : ValuationChart w K)

theorem ne_zero_of_valuation_eq_one {e : Ω} (he1 : w e = 1) : e ≠ 0 := fun h0 => by simp [h0] at he1

theorem pi_div_boundaryCoord_mem (i : Fin C.r) : algebraMap k Ω C.π * (C.x i)⁻¹ ∈ C.R := by
  classical
  have h : algebraMap k Ω C.π * (C.x i)⁻¹ = C.x0 * ∏ j ∈ Finset.univ.erase i, C.x j := by
    rw [← C.prod_eq, ← Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ i)]
    field_simp [C.boundaryCoord_ne_zero i]
  rw [h]
  exact mul_mem C.x0_mem.1 (prod_mem fun j _ => (C.x_mem j).1)

theorem pi_pow_div_boundaryCoord_zpow_mem (i : Fin C.r) (z : ℤ) : algebraMap k Ω C.π ^ z.toNat * (C.x i ^ z)⁻¹ ∈ C.R := by
  rcases z with n | n
  · have h : algebraMap k Ω C.π ^ (Int.ofNat n).toNat * (C.x i ^ (Int.ofNat n))⁻¹ =
        (algebraMap k Ω C.π * (C.x i)⁻¹) ^ n := by
      simp [mul_pow, inv_pow]
    rw [h]
    exact pow_mem (pi_div_boundaryCoord_mem C i) n
  · have h : algebraMap k Ω C.π ^ (Int.negSucc n).toNat * (C.x i ^ (Int.negSucc n))⁻¹ = C.x i ^ (n + 1) := by
      simp [zpow_negSucc]
    rw [h]
    exact pow_mem (C.x_mem i).1 _

theorem pi_pow_div_prod_boundaryCoord_zpow_mem (a : Fin C.r → ℤ) :
    algebraMap k Ω C.π ^ (∑ i, (a i).toNat) * (∏ i, C.x i ^ a i)⁻¹ ∈ C.R := by
  have h : algebraMap k Ω C.π ^ (∑ i, (a i).toNat) * (∏ i, C.x i ^ a i)⁻¹ =
      ∏ i, (algebraMap k Ω C.π ^ (a i).toNat * (C.x i ^ a i)⁻¹) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
  rw [h]
  exact prod_mem fun i _ => pi_pow_div_boundaryCoord_zpow_mem C i (a i)

theorem exists_pow_div_eq_mul_mem {b : Ω} (h : C.IsMonomial b) {ϖ : k} (_hϖ0 : ϖ ≠ 0) (hϖ1 : w (algebraMap k Ω ϖ) < 1) :
    ∃ N : ℕ, ∃ g ∈ C.R, algebraMap k Ω ϖ ^ N / b = algebraMap k Ω ϖ * g := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := h
  have hP0 : (∏ i, C.x i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.boundaryCoord_ne_zero i)
  have he0 : e ≠ 0 := ne_zero_of_valuation_eq_one he1
  have hγΩ : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
  have hπΩ : algebraMap k Ω C.π ≠ 0 := (_root_.map_ne_zero _).2 C.pi_ne
  have hc0 : γ * C.π ^ (∑ i, (a i).toNat) ≠ 0 := mul_ne_zero hγ (pow_ne_zero _ C.pi_ne)
  have hpos : 0 < w (algebraMap k Ω (γ * C.π ^ (∑ i, (a i).toNat))) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc0
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hϖ1
  have hc : w (algebraMap k Ω (ϖ ^ M / (γ * C.π ^ (∑ i, (a i).toNat)))) ≤ 1 := by
    rw [map_div₀, map_div₀, map_pow, map_pow]
    exact div_le_one_of_le₀ hM.le (by positivity)
  refine ⟨M + 1, algebraMap k Ω (ϖ ^ M / (γ * C.π ^ (∑ i, (a i).toNat))) * e⁻¹ *
      (algebraMap k Ω C.π ^ (∑ i, (a i).toNat) * (∏ i, C.x i ^ a i)⁻¹), ?_, ?_⟩
  · exact mul_mem (mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R hc) (C.inv_mem_of_valuation_eq_one he he1))
      (pi_pow_div_prod_boundaryCoord_zpow_mem C a)
  · simp only [map_div₀, map_mul, map_pow]
    field_simp
    ring

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials
