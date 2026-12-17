import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedPointUnitPolydiscInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_isGaussPointOfBall (hB : SpecLocalizationProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk)
    (hML : LogCharts.TaylorStableIdealEqSpanTerms vk) (hCB : MoveCommutesWithBall vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (q : PowerSeriesHom vk K C.CoordIndex) (R : Subalgebra vk.integer K) (h : K) (m : ℝ), IsTranslationBall vk q C.coord C.isMultiplicative →
    (∀ i, IsUnitIn η.R (C.x i)) → C.R ≤ R → IsPoint R → η.HasCenter R → h ∈ R → IsUnitIn η.R h → MapsCoeffsInto (rescaleBy (fun _ => h) q) R →
    0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q R m η₁ ∧ η₁.HasCenter R ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
      (∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f) ∧
      (IsLocalizationOf R η.R → ¬ IsInvariantUnderPolydisc η (fun _ => m) q → ∀ m', m < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q) ∧
      ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → IsInvariantUnderUnitPolydisc η τ → C.PreservesCoordinates τ → IsInvariantUnderUnitPolydisc η₁ τ := by
  intro K _ _ η Cr q R h m hb hx hle hpt hcen hh hU hkeep hm0 hmh
  obtain ⟨-, -, hfr, -⟩ := hB.pt hpt
  have hm1 := radius_le_one_of_lt_sq hcen hh hmh
  have P : PushSupportHypotheses q η R h m := pushSupportHypotheses_of_isDeformationMap hb.1 hcen hh hU hkeep hm0 hmh
    (fun f hf hf0 => exists_coeff_pos_of_mem hB hWeightedBoundProperties hRS hSA hPowerSeriesExtension hK hML Cr q hb hx hcen hU hkeep hm0 hm1 hf hf0)
  refine ⟨P.pushedPoint hWeightedBoundProperties hfr, ⟨rfl, fun f hf => ?_⟩, P.pushedPoint_hasCenter hWeightedBoundProperties hfr hcen, P.isInvariantUnderPolydisc_pushedPoint hWeightedBoundProperties hSA hPowerSeriesExtension hb hfr,
    fun f hf hf0 hdf => ?_, fun hloc hnf m' hmm hf1 => P.not_isInvariantUnderPolydisc_pushedPoint_of_lt hWeightedBoundProperties hSA hPowerSeriesExtension hb hfr hloc hnf m' hmm hf1,
    fun τ hτ hfix hkept => isInvariantUnderUnitPolydisc_pushedPoint hB hWeightedBoundProperties hCB hRS hPowerSeriesExtension Cr q hb P hle hfr τ hτ hfix hkept⟩
  · rw [PushSupportHypotheses.pushedPoint_apply, P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr hf]
    refine ⟨P.isBoundedOnPolydisc_radiusGaussNorm f hf, ?_⟩
    obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_eq_radiusGaussNorm f hf
    exact ⟨d, by rw [← hd, gaussNormTerm, radiusPow_const]⟩
  · rw [PushSupportHypotheses.pushedPoint_apply, P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr hf, P.radiusGaussNorm_eq_apply_of_div_mem f hf hf0 hdf]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
