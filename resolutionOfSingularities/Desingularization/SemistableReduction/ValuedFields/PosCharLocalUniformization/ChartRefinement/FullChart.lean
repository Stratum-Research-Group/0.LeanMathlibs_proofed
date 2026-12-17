import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.ExponentSubgroup
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} {C : MonomialChart w K} (D : RefinementData C)

theorem chart_isFull {s : ℝ≥0} (hs0 : s ≤ w D.x0') (hs : ∀ i, s ≤ w (D.x' i)) {ψ : Ω} {γ : k} {e : Ω}
    (he : e ∈ C.R) (he1 : w e = 1) {a : Fin C.r → ℤ} (hψ : ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i)
    (hlt : w ψ < 1) (hb : w ψ < s ^ monomialDegree a) : D.chart.IsContainedInFull ψ := by
  set N := negPart a with hN
  have hx'ne : ∀ i, D.x' i ≠ 0 := fun i h => (C.valIndep.1 i) (by rw [D.heq i, h, mul_zero])
  have hP0 : D.x0' * ∏ i, D.x' i ≠ 0 := by
    rw [D.chart_prod_eq]
    exact (map_ne_zero _).2 D.chart_uniformizer_ne_zero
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
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (key i).symm
  have hϖ : algebraMap k Ω (γ * (∏ i, D.γ i ^ a i) / D.refinedUniformizer ^ N) * (D.x0' * ∏ i, D.x' i) ^ N =
      algebraMap k Ω γ * ∏ i, algebraMap k Ω (D.γ i) ^ a i := by
    rw [map_div₀, map_mul, map_prod, map_pow, ← D.chart_prod_eq, div_mul_cancel₀ _ (pow_ne_zero _ hP0)]
    simp only [map_zpow₀]
  have hψg : ψ = algebraMap k Ω (γ * (∏ i, D.γ i ^ a i) / D.refinedUniformizer ^ N) *
      (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) := by
    rw [hψ, D.prod_coord_zpow, hPn]
    linear_combination (-(e * ∏ i, D.x' i ^ a i)) * hϖ
  have hgR : e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat ∈ D.chart.R :=
    mul_mem (mul_mem (D.subring_le he) (pow_mem (le_center _ D.chart_distinguishedCoord_mem) _))
      (prod_mem fun i _ => pow_mem (le_center _ (D.chart_coord_mem i)) _)
  have hglow : s ^ monomialDegree a ≤ w (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) := by
    rw [map_mul, map_mul, he1, one_mul, map_pow, map_prod, monomialDegree, ← hN, pow_add]
    simp only [map_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul (pow_le_pow_left₀ zero_le hs0 _)
      (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => pow_le_pow_left₀ zero_le (hs i) _)
      zero_le zero_le
  refine ⟨_, ?_, _, hgR, hψg⟩
  by_contra hc
  rw [not_lt] at hc
  have hle : w (e * D.x0' ^ N * ∏ i, D.x' i ^ (a i + N).toNat) ≤ w ψ := by
    conv_rhs => rw [hψg, map_mul]
    exact le_mul_of_one_le_left zero_le hc
  exact absurd hb (not_lt.2 (hglow.trans hle))

theorem chart_center_mem {s : ℝ≥0} (hs0 : s ≤ w D.x0') (hs : ∀ i, s ≤ w (D.x' i)) {ψ : Ω} {γ : k} (hγ : γ ≠ 0)
    {e : Ω} (he : e ∈ C.R) (he1 : w e = 1) {a : Fin C.r → ℤ}
    (hψ : ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i) (hb : w ψ < 1 → w ψ < s ^ monomialDegree a) :
    D.chart.HasCenterOn ψ := by
  refine ⟨D.chart_mono ⟨γ, hγ, e, he, he1, a, hψ⟩, fun h1 => ?_,
    fun hlt => D.chart_isFull hs0 hs he he1 hψ hlt (hb hlt)⟩
  rcases h1.lt_or_eq with hlt | heq
  · obtain ⟨ϖ, hϖ, g, hg, hψg⟩ := D.chart_isFull hs0 hs he he1 hψ hlt (hb hlt)
    rw [hψg]
    exact mul_mem (mem_of_isIntegral _ hϖ.le) hg
  · have hwψ : w ψ = w (algebraMap k Ω γ) * ∏ i, w (C.x i) ^ a i := by
      rw [hψ, map_mul, map_mul, he1, mul_one, map_prod]
      simp only [map_zpow₀]
    have hprod : ∏ i, w (C.x i) ^ a i = (w.comap (algebraMap k Ω)) γ⁻¹ := by
      rw [Valuation.comap_apply, map_inv₀, map_inv₀]
      exact eq_inv_of_mul_eq_one_right (hwψ.symm.trans heq)
    have ha0 : a = 0 := C.valIndep.2 a γ⁻¹ (inv_ne_zero hγ) hprod
    subst ha0
    have hγ1 : w (algebraMap k Ω γ) = 1 := by simpa using hwψ.symm.trans heq
    rw [hψ]
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    exact D.subring_le (mul_mem (mem_of_isIntegral _ hγ1.le) he)

end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData
