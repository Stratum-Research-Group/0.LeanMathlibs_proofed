import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateTranslationUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_pos_bounds_of_pos_of_le_one {t D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hD : 1 ≤ D) :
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

theorem boundaryCoord_mem_nonunitsIn (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (i : Fin Cr.r) : Cr.x i ∈ nonunitsIn Cr.R :=
  (hR.mon Cr).1 i

theorem boundaryCoord_mem_ring (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (i : Fin Cr.r) : Cr.x i ∈ Cr.R :=
  (boundaryCoord_mem_nonunitsIn hR Cr i).1

theorem frameCoord_mem_ring {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (j : Fin Cr.s) : Cr.x' j ∈ Cr.R := by
  have : Cr.x' j ∈ nonunitsIn Cr.R := by rw [Cr.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

theorem div_boundaryCoord_mem_of_div_prod_mem (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {p : K}
    (hp : p / ((∏ i, Cr.x i) * ∏ j, Cr.x' j) ∈ Cr.R) (i : Fin Cr.r) : p / Cr.x i ∈ Cr.R := by
  classical
  have e : p / Cr.x i = (p / ((∏ j, Cr.x j) * ∏ j, Cr.x' j)) * ((∏ j ∈ Finset.univ.erase i, Cr.x j) * ∏ j, Cr.x' j) := by
    rw [← Finset.mul_prod_erase Finset.univ Cr.x (Finset.mem_univ i)]
    have hx := Cr.x_ne i
    have hne : ∏ j ∈ Finset.univ.erase i, Cr.x j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => Cr.x_ne j)
    have hne' : ∏ j, Cr.x' j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => (Cr.x'unit j).2.1)
    field_simp
  rw [e]
  exact Cr.R.mul_mem hp (Cr.R.mul_mem (Cr.R.prod_mem fun j _ => boundaryCoord_mem_ring hR Cr j) (Cr.R.prod_mem fun j _ => frameCoord_mem_ring Cr j))

theorem div_frameCoord_mem_of_div_prod_mem (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {p : K}
    (hp : p / ((∏ i, Cr.x i) * ∏ j, Cr.x' j) ∈ Cr.R) (i : Fin Cr.s) : p / Cr.x' i ∈ Cr.R := by
  classical
  have e : p / Cr.x' i = (p / ((∏ j, Cr.x j) * ∏ j, Cr.x' j)) * ((∏ j, Cr.x j) * ∏ j ∈ Finset.univ.erase i, Cr.x' j) := by
    rw [← Finset.mul_prod_erase Finset.univ Cr.x' (Finset.mem_univ i)]
    have hx := (Cr.x'unit i).2.1
    have hne : ∏ j ∈ Finset.univ.erase i, Cr.x' j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => (Cr.x'unit j).2.1)
    have hne' : ∏ j, Cr.x j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => Cr.x_ne j)
    field_simp
  rw [e]
  exact Cr.R.mul_mem hp (Cr.R.mul_mem (Cr.R.prod_mem fun j _ => boundaryCoord_mem_ring hR Cr j) (Cr.R.prod_mem fun j _ => frameCoord_mem_ring Cr j))

theorem exists_pow_div_coord_mem (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {R : Subalgebra vk.integer K} {p : K} (hb : LiesOverRegularRing Cr R p) :
    ∃ n₀ : ℕ, ∀ M ≥ n₀, ∀ i : Cr.CoordIndex, Cr.isMultiplicative i = true → p ^ M / Cr.coord i ∈ R := by
  obtain ⟨hCR, hpC, -, ⟨n, hpx⟩, -⟩ := hb
  refine ⟨n, fun M hM i hi => ?_⟩
  have key : ∀ y : K, p ^ n / y ∈ Cr.R → p ^ M / y ∈ R := fun y hy => by
    have e : p ^ M / y = p ^ (M - n) * (p ^ n / y) := by
      rw [mul_div_assoc', ← pow_add, Nat.sub_add_cancel hM]
    rw [e]; exact R.mul_mem (R.pow_mem (hCR hpC) _) (hCR hy)
  rcases i with a | b | c | e
  · exact key _ (div_boundaryCoord_mem_of_div_prod_mem hR Cr hpx a)
  · simp [FramedSemistableRing.isMultiplicative] at hi
  · simp [FramedSemistableRing.isMultiplicative] at hi
  · exact key _ (div_frameCoord_mem_of_div_prod_mem hR Cr hpx e)

theorem isUnitIn_boundaryCoord_of_isUnitIn (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {R S : Subalgebra vk.integer K} {p : K} (hb : LiesOverRegularRing Cr R p)
    (hRS : R ≤ S) (hpu : IsUnitIn S p) (i : Fin Cr.r) : IsUnitIn S (Cr.x i) := by
  obtain ⟨hCR, hpC, -, ⟨n, hpx⟩, -⟩ := hb
  have hd := hRS (hCR (div_boundaryCoord_mem_of_div_prod_mem hR Cr hpx i))
  have hx := Cr.x_ne i
  refine ⟨hRS (hCR (boundaryCoord_mem_ring hR Cr i)), hx, ?_⟩
  have hpn := ExtensionFixing.isUnitIn_pow hpu n
  have e : (Cr.x i)⁻¹ = p ^ n / Cr.x i * (p ^ n)⁻¹ := by
    have := hpn.2.1
    field_simp
  rw [e]; exact S.mul_mem hd hpn.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
