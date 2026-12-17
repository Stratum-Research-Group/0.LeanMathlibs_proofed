import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateBallUniqueness
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_pos_constants_of_le_one {t D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hD : 1 ≤ D) :
    ∃ cap m₀ : ℝ, 0 < cap ∧ cap < t ^ 4 ∧ D * cap ≤ 1 ∧ cap < 1 ∧ 0 < m₀ ∧
      D ^ 2 * (2 * m₀ / t ^ 2) * 2 ≤ cap ∧ m₀ < t ^ 2 ∧ 2 * m₀ / t ^ 2 ≤ 1 ∧ m₀ ≤ t ∧ m₀ < 1 := by
  have hD0 : 0 < D := by linarith
  have ht4 : 0 < t ^ 4 := by positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have ht4le : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
  have ht2le : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have ht2t : t ^ 2 ≤ t := by nlinarith
  set cap := min (t ^ 4 / 2) (1 / D) with hcap
  have hc0 : 0 < cap := lt_min (by positivity) (by positivity)
  have hc1 : cap ≤ t ^ 4 / 2 := min_le_left _ _
  have hc2 : cap ≤ 1 / D := min_le_right _ _
  have hcap4 : cap < t ^ 4 := by linarith
  have hDc : D * cap ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc2 hD0.le
    rwa [mul_one_div_cancel hD0.ne'] at this
  have hcl1 : cap < 1 := by linarith
  set m₀ := cap * t ^ 2 / (4 * D ^ 2) with hm
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hm0 : 0 < m₀ := by positivity
  have key : D ^ 2 * (2 * m₀ / t ^ 2) * 2 = cap := by
    rw [hm]; field_simp; ring
  have hmle : m₀ ≤ cap * t ^ 2 / 4 := by
    rw [hm]; apply div_le_div_of_nonneg_left (by positivity) (by norm_num); nlinarith
  have hmt : m₀ < t ^ 2 := by
    calc m₀ ≤ cap * t ^ 2 / 4 := hmle
      _ < t ^ 2 := by nlinarith
  refine ⟨cap, m₀, hc0, hcap4, hDc, hcl1, hm0, key.le, hmt, ?_, by linarith, by linarith⟩
  rw [div_le_one ht2]
  nlinarith

theorem monomialCoord_mem_nonUnits (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (i : Fin Cr.r) : Cr.x i ∈ Desingularization.LogRegularModels.nonUnits Cr.R :=
  (hR.mon Cr).1 i

theorem monomialCoord_mem (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (i : Fin Cr.r) : Cr.x i ∈ Cr.R :=
  (monomialCoord_mem_nonUnits hR Cr i).1

theorem div_monomialCoord_mem_of_div_prod_mem (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {p : K} (hp : p / ∏ i, Cr.x i ∈ Cr.R) (i : Fin Cr.r) :
    p / Cr.x i ∈ Cr.R := by
  classical
  have e : p / Cr.x i = (p / ∏ j, Cr.x j) * ∏ j ∈ Finset.univ.erase i, Cr.x j := by
    rw [← Finset.mul_prod_erase Finset.univ Cr.x (Finset.mem_univ i)]
    have hx := Cr.x_ne i
    have hne : ∏ j ∈ Finset.univ.erase i, Cr.x j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => Cr.x_ne j)
    field_simp
  rw [e]
  exact Cr.R.mul_mem hp (Cr.R.prod_mem fun j _ => monomialCoord_mem hR Cr j)

theorem pow_div_monomialCoord_mem (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {R : Subalgebra k K} {p : K} (hb : LiesOverRegular Cr R p)
    {M : ℕ} (hM : 1 ≤ M) (i : Fin Cr.r) : p ^ M / Cr.x i ∈ R := by
  obtain ⟨hCR, hpC, -, hpx, -⟩ := hb
  have e : p ^ M / Cr.x i = p ^ (M - 1) * (p / Cr.x i) := by
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hM]
  rw [e]
  exact R.mul_mem (R.pow_mem (hCR hpC) _) (hCR (div_monomialCoord_mem_of_div_prod_mem hR Cr hpx i))

theorem isUnitIn_monomialCoord_of_isUnitIn (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {R S : Subalgebra k K} {p : K} (hb : LiesOverRegular Cr R p)
    (hRS : R ≤ S) (hpu : Desingularization.LogRegularModels.IsUnitIn S p) (i : Fin Cr.r) : Desingularization.LogRegularModels.IsUnitIn S (Cr.x i) := by
  obtain ⟨hCR, hpC, -, hpx, -⟩ := hb
  have hd := hRS (hCR (div_monomialCoord_mem_of_div_prod_mem hR Cr hpx i))
  have hx := Cr.x_ne i
  refine ⟨hRS (hCR (monomialCoord_mem hR Cr i)), hx, ?_⟩
  have e : (Cr.x i)⁻¹ = p / Cr.x i * p⁻¹ := by
    field_simp [hpu.2.1]
  rw [e]; exact S.mul_mem hd hpu.2.2

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
