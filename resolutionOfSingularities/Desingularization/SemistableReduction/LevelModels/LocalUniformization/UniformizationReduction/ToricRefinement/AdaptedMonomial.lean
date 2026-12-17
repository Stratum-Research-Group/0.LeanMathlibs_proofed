import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.MonomialRescaledChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.ChartRescaling

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} {C : ValuationChart w K} (D : ChartRescaling C)

theorem isGroundMaximalIdealMultiple_of_valuation_lt_pow {s : ℝ≥0} (hs0 : s ≤ w D.x0') (hs : ∀ i, s ≤ w (D.x' i)) {ψ : Ω} {γ : k} {e : Ω}
    (he : e ∈ C.R) (he1 : w e = 1) {a : Fin C.r → ℤ} (hψ : ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i)
    (hlt : w ψ < 1) (hb : w ψ < s ^ shiftedMonomialDegree a) : D.rescaledChart.IsGroundMaximalIdealMultiple ψ := by
  set N := negPartSum a with hN
  have hx'ne : ∀ i, D.x' i ≠ 0 := fun i h => (C.valIndep.1 i) (by rw [D.heq i, h, mul_zero])
  have hP0 : D.x0' * ∏ i, D.x' i ≠ 0 := by rw [D.rescaledComplementCoord_mul_prod_eq_rescaledPi]; exact (map_ne_zero _).2 D.rescaledPi_ne_zero
  have hna : ∀ i, 0 ≤ a i + N := by
    intro i
    have h1 : (-a i).toNat ≤ N :=
      Finset.single_le_sum (f := fun j => (-a j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (-a i)
    omega
  have key : ∀ i, D.x' i ^ a i * D.x' i ^ N = D.x' i ^ (a i + N).toNat := by
    intro i
    rw [← zpow_natCast (D.x' i) N, ← zpow_add₀ (hx'ne i), ← zpow_natCast, Int.toNat_of_nonneg (hna i)]
  have hPn : ∏ i, D.x' i ^ (a i + N).toNat = (∏ i, D.x' i ^ a i) * (∏ i, D.x' i) ^ N := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (key i).symm
  have hϖ : algebraMap k Ω (γ * (∏ i, D.γ i ^ a i) / D.rescaledPi ^ N) * (D.x0' * ∏ i, D.x' i) ^ N =
      algebraMap k Ω γ * ∏ i, algebraMap k Ω (D.γ i) ^ a i := by
    rw [map_div₀, map_mul, map_prod, map_pow, ← D.rescaledComplementCoord_mul_prod_eq_rescaledPi, div_mul_cancel₀ _ (pow_ne_zero _ hP0)]
    simp only [map_zpow₀]
  have hψg : ψ = algebraMap k Ω (γ * (∏ i, D.γ i ^ a i) / D.rescaledPi ^ N) *
      (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) := by
    rw [hψ, D.prod_boundaryCoord_zpow, hPn]; linear_combination (-(e * ∏ i, D.x' i ^ a i)) * hϖ
  have hgR : e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat ∈ D.rescaledChart.R :=
    mul_mem (mul_mem (D.ring_le_localizationAtCenter_rescaledAffineRing he) (pow_mem (le_localizationAtCenterSubalgebra _ D.rescaledComplementCoord_mem) _))
      (prod_mem fun i _ => pow_mem (le_localizationAtCenterSubalgebra _ (D.rescaledBoundaryCoord_mem i)) _)
  have hglow : s ^ shiftedMonomialDegree a ≤ w (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) := by
    rw [map_mul, map_mul, he1, one_mul, map_pow, map_prod, shiftedMonomialDegree, ← hN, pow_add]
    simp only [map_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul (pow_le_pow_left₀ zero_le hs0 _)
      (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => pow_le_pow_left₀ zero_le (hs i) _) zero_le zero_le
  refine ⟨_, ?_, _, hgR, hψg⟩
  by_contra hc
  rw [not_lt] at hc
  have : w (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) ≤ w ψ := by
    conv_rhs => rw [hψg, map_mul]
    exact le_mul_of_one_le_left zero_le hc
  exact absurd hb (not_lt.2 (hglow.trans this))

theorem isAdaptedMonomial_of_valuation_lt_pow {s : ℝ≥0} (hs0 : s ≤ w D.x0') (hs : ∀ i, s ≤ w (D.x' i)) {ψ : Ω} {γ : k} (hγ : γ ≠ 0)
    {e : Ω} (he : e ∈ C.R) (he1 : w e = 1) {a : Fin C.r → ℤ}
    (hψ : ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i) (hb : w ψ < 1 → w ψ < s ^ shiftedMonomialDegree a) :
    D.rescaledChart.IsAdaptedMonomial ψ := by
  refine ⟨D.isMonomial_rescaledChart_of_isMonomial ⟨γ, hγ, e, he, he1, a, hψ⟩, fun h1 => ?_,
    fun hlt => D.isGroundMaximalIdealMultiple_of_valuation_lt_pow hs0 hs he he1 hψ hlt (hb hlt)⟩
  rcases h1.lt_or_eq with hlt | heq
  · obtain ⟨ϖ, hϖ, g, hg, hψg⟩ := D.isGroundMaximalIdealMultiple_of_valuation_lt_pow hs0 hs he he1 hψ hlt (hb hlt)
    rw [hψg]; exact mul_mem (algebraMap_mem_of_valuation_le_one _ hϖ.le) hg
  · have hwψ : w ψ = w (algebraMap k Ω γ) * ∏ i, w (C.x i) ^ a i := by
      rw [hψ, map_mul, map_mul, he1, mul_one, map_prod]; simp only [map_zpow₀]
    have hprod : ∏ i, w (C.x i) ^ a i = (w.comap (algebraMap k Ω)) γ⁻¹ := by
      rw [Valuation.comap_apply, map_inv₀, map_inv₀]
      exact eq_inv_of_mul_eq_one_right (hwψ.symm.trans heq)
    have ha0 : a = 0 := C.valIndep.2 a γ⁻¹ (inv_ne_zero hγ) hprod
    subst ha0
    have hγ1 : w (algebraMap k Ω γ) = 1 := by simpa using hwψ.symm.trans heq
    rw [hψ]; simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    exact D.ring_le_localizationAtCenter_rescaledAffineRing (mul_mem (algebraMap_mem_of_valuation_le_one _ hγ1.le) he)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.ChartRescaling
