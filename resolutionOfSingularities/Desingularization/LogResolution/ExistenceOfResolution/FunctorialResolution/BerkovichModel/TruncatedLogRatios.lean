import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.TruncatedLogRatios
open AlgebraicGeometry CategoryTheory

universe u

section

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio (t : ℝ) (M : ℕ) (r : ℝ) : ℝ := Real.log (max r (t ^ M)) / Real.log t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.min_add_min_min {a a' m : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hm : 0 ≤ m) :
    min (a + a') m = min (min a m + min a' m) m := by
  rcases le_total a m with h | h <;> rcases le_total a' m with h' | h'
  · rw [min_eq_left h, min_eq_left h']
  · rw [min_eq_left h, min_eq_right h', min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_left h', min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_right h', min_eq_right (by linarith), min_eq_right (by linarith)]

section
variable {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
include ht0 ht1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos (M : ℕ) {r : ℝ} (hr : 0 < r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r = min (Real.log r / Real.log t) M := by
  have hl : Real.log t < 0 := Real.log_neg ht0 ht1
  have hpos : 0 < t ^ M := pow_pos ht0 M
  have hM : Real.log (t ^ M) / Real.log t = M := by
    rw [Real.log_pow]; exact mul_div_cancel_right₀ _ hl.ne
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio
  rcases le_total r (t ^ M) with h | h
  · rw [max_eq_right h, hM, min_eq_right]
    rw [le_div_iff_of_neg hl]
    have := Real.log_le_log hr h
    rw [Real.log_pow] at this
    linarith
  · rw [max_eq_left h, min_eq_left]
    rw [div_le_iff_of_neg hl]
    have := Real.log_le_log hpos h
    rw [Real.log_pow] at this
    linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero (M : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M 0 = M := by
  have hl : Real.log t < 0 := Real.log_neg ht0 ht1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio
  rw [max_eq_right (pow_pos ht0 M).le, Real.log_pow]
  exact mul_div_cancel_right₀ _ hl.ne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc (M : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r ≤ M :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_ratio_mem_Icc M hr0 hr1 ht0 ht1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_div_log_nonneg {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : 0 ≤ Real.log r / Real.log t :=
  div_nonneg_of_nonpos (Real.log_nonpos hr.le hr1) (Real.log_neg ht0 ht1).le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_trunc {M M' : ℕ} (hMM : M ≤ M') {r : ℝ} (hr0 : 0 ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r = min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M' r) M := by
  have hc : (M : ℝ) ≤ M' := by exact_mod_cast hMM
  rcases hr0.lt_or_eq with hr | hr
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M' hr, min_assoc, min_eq_right hc]
  · subst hr
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, min_eq_right hc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_max {r r' : ℝ} (M : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M (max r r') = min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r') := by
  have hl : Real.log t < 0 := Real.log_neg ht0 ht1
  rcases hr0.lt_or_eq with hr | hr
  · rcases hr0'.lt_or_eq with hr' | hr'
    · rcases le_total r r' with h | h
      · rw [max_eq_right h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr']
        have : Real.log r' / Real.log t ≤ Real.log r / Real.log t :=
          div_le_div_of_nonpos_of_le hl.le (Real.log_le_log hr h)
        exact (min_eq_right (min_le_min_right _ this)).symm
      · rw [max_eq_left h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr']
        have : Real.log r / Real.log t ≤ Real.log r' / Real.log t :=
          div_le_div_of_nonpos_of_le hl.le (Real.log_le_log hr' h)
        exact (min_eq_left (min_le_min_right _ this)).symm
    · subst hr'
      rw [max_eq_left hr0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, min_eq_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 M hr0 hr1).2]
  · subst hr
    rw [max_eq_right hr0', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, min_eq_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 M hr0' hr1').2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mul {r r' : ℝ} (M : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M (r * r') = min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M r') M := by
  rcases hr0.lt_or_eq with hr | hr
  · rcases hr0'.lt_or_eq with hr' | hr'
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M (mul_pos hr hr'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M hr',
        Real.log_mul hr.ne' hr'.ne', add_div]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.min_add_min_min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_div_log_nonneg ht0 ht1 hr hr1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_div_log_nonneg ht0 ht1 hr' hr1') (Nat.cast_nonneg M)
    · subst hr'
      rw [mul_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, min_eq_right (by linarith [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 M hr0 hr1).1])]
  · subst hr
    rw [zero_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1, min_eq_right (by linarith [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 M hr0' hr1').1])]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_self (M : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio t M t = min 1 (M : ℝ) := by
  have hl : Real.log t < 0 := Real.log_neg ht0 ht1
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio, max_eq_right ht1.le]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_of_pos ht0 ht1 M ht0, div_self hl.ne, min_eq_left (by exact_mod_cast hM)]

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates_eq_truncatedLogRatio {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio (P.boundaryNorm : ℝ) x.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point x.1) := rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.log_coordinates_axioms_of_norm {p : ℕ} [Fact p.Prime] (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormSup.{u} p) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormMultiplicative.{u} p) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormPrincipal.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinatesSatisfyAxioms.{u} p := by
  intro E P hP
  have hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint P.valuation P.chart P.point := hP.2.2.2.1
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point E.I = 0 := hP.2.2.2.2.2.1
  obtain ⟨ht0, ht1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP
  have n0 := fun J => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg P.valuation P.chart P.point J
  have n1 := fun J => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_le_one P.valuation P.chart P.point J
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates_eq_truncatedLogRatio]
  refine ⟨⟨⟨⟨⟨fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 x.2 (n0 _) (n1 _), ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro J M M' hMM
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_trunc ht0 ht1 hMM (n0 J)
  · intro J J' M
    rw [hs E.EE P.Coefficients P.valuation P.chart P.point hch J J']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_max ht0 ht1 M (n0 J) (n1 J) (n0 J') (n1 J')
  · intro J J' M
    rw [hm E.EE P.Coefficients P.valuation P.chart P.point hch J J']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mul ht0 ht1 M (n0 J) (n1 J) (n0 J') (n1 J')
  · intro M
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E) = (P.boundaryNorm : ℝ) := hf E.EE P.Coefficients P.valuation P.chart P.point hch E.boundaryFunction
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_self ht0 ht1 M
  · intro M
    rw [hI]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_zero ht0 ht1 M

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.TruncatedLogRatios
