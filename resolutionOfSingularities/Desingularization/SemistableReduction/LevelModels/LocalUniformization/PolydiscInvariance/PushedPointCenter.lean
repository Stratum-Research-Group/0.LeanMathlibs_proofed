import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_coeff_pos_of_mem (hB : SpecLocalizationProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk)
    (hML : LogCharts.TaylorStableIdealEqSpanTerms vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (q : PowerSeriesHom vk K Cr.CoordIndex) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative)
    (hx : ∀ i, IsUnitIn η.R (Cr.x i)) {R : Subalgebra vk.integer K} (hcen : η.HasCenter R) {h : K} (hU : IsUnitIn η.R h)
    (hkeep : MapsCoeffsInto (rescaleBy (fun _ => h) q) R) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {f : K} (hf : f ∈ R) (hf0 : f ≠ 0) : ∃ d, 0 < η.v (coeff d (q f)) := by
  obtain ⟨-, -, hfrac, -⟩ := hB.pt Cr.pt
  obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfrac f
  have ha0 : a ≠ 0 := by rintro rfl; exact hf0 (zero_div b)
  obtain ⟨d₁, hd₁⟩ := exists_coeff_pos_of_ne_zero hRS hSA hPowerSeriesExtension hK hML Cr q hb hx ha ha0
  by_contra hall
  push_neg at hall
  have hρ : ∀ _ : Cr.CoordIndex, (0 : ℝ) ≤ m := fun _ => hm0.le
  have hcm : ∀ e, coeff e (q (a / b)) ∈ η.R := by
    intro e
    have h1 := hkeep _ hf e
    simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at h1
    have e1 : coeff e (q (a / b)) = h ^ Finsupp.degree e * coeff e (q (a / b)) * h⁻¹ ^ Finsupp.degree e := by
      rw [mul_comm (h ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
    rw [e1]; exact η.R.mul_mem (hcen.1 h1) (η.R.pow_mem hU.2.2 _)
  have bf : IsBoundedOnPolydisc η (fun _ => m) (q (a / b)) 0 :=
    ⟨hcm, fun d => by rw [le_antisymm (hall d) (η.nonneg _), zero_mul]⟩
  have bb : IsBoundedOnPolydisc η (fun _ => m) (q b) 1 :=
    hWeightedBoundProperties.keeps Cr.cen (fun _ => ⟨hm0.le, hm1⟩) ((preservesCoordinates_ball hRS hPowerSeriesExtension Cr q hb).1 b hb')
  have hm := hWeightedBoundProperties.mul hρ bf bb
  rw [← map_mul, div_mul_cancel₀ a hb0, zero_mul] at hm
  have h2 := hm.2 d₁
  have h3 := mul_pos hd₁ (radiusPow_pos hm0 d₁)
  linarith

variable {σ : Type}

theorem pushSupportHypotheses_of_isDeformationMap {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {h : K} {m : ℝ} (hq : IsDeformationMap q)
    (hcen : η.HasCenter R) (hh : h ∈ R) (hU : IsUnitIn η.R h) (hkeep : MapsCoeffsInto (rescaleBy (fun _ => h) q) R)
    (hm0 : 0 < m) (hmh : m < η.v h ^ 2) (hpos : ∀ f ∈ R, f ≠ 0 → ∃ d, 0 < η.v (coeff d (q f))) :
    PushSupportHypotheses q η R h m :=
  ⟨hq, hcen.1, fun f hf => (hcen.2 f hf).1, hh, hU, hkeep, hm0, hmh, hpos⟩

theorem radius_le_one_of_lt_sq {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {h : K} {m : ℝ} (hcen : η.HasCenter R) (hh : h ∈ R)
    (hmh : m < η.v h ^ 2) : m ≤ 1 := by
  have h1 : η.v h ^ 2 ≤ 1 := pow_le_one₀ (η.nonneg h) (hcen.2 h hh).1
  linarith

namespace PushSupportHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushSupportHypotheses q η R h m)
include P

lemma pushedPoint_hasCenter (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra R) (hcen : η.HasCenter R) : (P.pushedPoint hWeightedBoundProperties hfr).HasCenter R := by
  refine ⟨le_top, fun f hf => ?_⟩
  rw [pushedPoint_apply, P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr hf, ← (hcen.2 f hf).2]
  exact ⟨P.radiusGaussNorm_le_one f hf, fun h' => lt_of_le_of_lt (P.apply_le_radiusGaussNorm f hf) h',
    fun h' => lt_of_le_of_lt (P.radiusGaussNorm_le_max f hf) (max_lt h' P.radius_div_lt_one)⟩

lemma not_isInvariantUnderPolydisc_pushedPoint_of_lt (hWeightedBoundProperties : WeightedBoundProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool}
    (hb : IsTranslationBall vk q x ε) (hfr : IsFractionSubalgebra R) (hloc : IsLocalizationOf R η.R) (hnf : ¬ IsInvariantUnderPolydisc η (fun _ => m) q)
    (m' : ℝ) (hmm : m < m') (hf1 : IsInvariantUnderPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m') q) : False := by
  obtain ⟨f, hf, hbad⟩ : ∃ f ∈ R, ¬ IsBoundedOnPolydisc η (fun _ => m) (q f) (η.v f) := by
    by_contra hne; push_neg at hne; exact hnf (hWeightedBoundProperties.frac q P.radius_nonneg hb.1 hloc hne)
  obtain ⟨d₁, hd₁⟩ : ∃ d, η.v f < gaussNormTerm η (fun _ => m) (q f) d := by
    by_contra hn; push_neg at hn; exact hbad ⟨fun d => P.coeff_mem_support f hf d, fun d => hn d⟩
  obtain ⟨d₀, hd₀⟩ := P.exists_gaussNormTerm_eq_radiusGaussNorm f hf
  have hnu : η.v f < radiusGaussNorm q η m f := lt_of_lt_of_le hd₁ (P.tm_le_nu f hf d₁)
  have hd0ne : d₀ ≠ 0 := by rintro rfl; rw [P.gaussNormTerm_zero] at hd₀; linarith
  have htm : 0 < gaussNormTerm η (fun _ => m) (q f) d₀ := by rw [hd₀]; linarith [η.nonneg f]
  have hcpos : 0 < η.v (coeff d₀ (q f)) := by
    rcases (η.nonneg (coeff d₀ (q f))).lt_or_eq with h1 | h1
    · exact h1
    · unfold gaussNormTerm at htm; rw [← h1, zero_mul] at htm; exact absurd htm (lt_irrefl 0)
  have bc := P.isBoundedOnPolydisc_coeff hWeightedBoundProperties hSA hPowerSeriesExtension hb f hf d₀
  have hv1 : η.v (coeff d₀ (q f)) ≤ (P.pushedPoint hWeightedBoundProperties hfr).v (coeff d₀ (q f)) := by
    rw [pushedPoint_apply, P.quotientValue_eq_gaussNorm hWeightedBoundProperties hfr _ _ (P.pow_degree_mul_coeff_mem f hf d₀) bc, ← P.gaussNormTerm_zero (coeff d₀ (q f))]
    exact gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm bc) 0
  have hb1 := (hf1 f trivial).2 d₀
  have e2 : (P.pushedPoint hWeightedBoundProperties hfr).v f = radiusGaussNorm q η m f := by rw [pushedPoint_apply, P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr hf]
  rw [e2, radiusPow_const] at hb1
  have hpow : m ^ Finsupp.degree d₀ < m' ^ Finsupp.degree d₀ :=
    pow_lt_pow_left₀ hmm P.m0.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])
  unfold gaussNormTerm at hd₀
  rw [radiusPow_const] at hd₀
  have h4 : η.v (coeff d₀ (q f)) * m ^ Finsupp.degree d₀ < η.v (coeff d₀ (q f)) * m' ^ Finsupp.degree d₀ :=
    mul_lt_mul_of_pos_left hpow hcpos
  have h5 : η.v (coeff d₀ (q f)) * m' ^ Finsupp.degree d₀ ≤
      (P.pushedPoint hWeightedBoundProperties hfr).v (coeff d₀ (q f)) * m' ^ Finsupp.degree d₀ :=
    mul_le_mul_of_nonneg_right hv1 (pow_nonneg (P.m0.le.trans hmm.le) _)
  linarith

end PushSupportHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
