import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedPointInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem existsPushedValuation (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (hBase : SpecLocalizationProperties vk) : ExistsPushedValuation vk := by
  intro K _ _ σ _ q x ε η A R₀ h hb htop hfr hR hc hh hkeep m hm hmh
  have hloc := hBase.spec_iff.1 hR
  have P : PushHypotheses q η A h m := ⟨hb.1, htop, fun f hf => (hc.2 f (hloc.2.1 hf)).1, hh, hkeep, hm, hmh⟩
  refine ⟨P.pushedPoint hWeightedBoundProperties hfr, ⟨rfl, fun f hf => ?_⟩, ⟨fun _ _ => trivial, fun f hf => ?_⟩, P.isInvariantUnderPolydisc_pushedPoint hWeightedBoundProperties hA hB hb hfr,
    fun f hf0 hfix => ?_, fun f hf hf0 hdf => ?_⟩
  · rw [PushHypotheses.pushedPoint_toFun, P.quotientValue_of_mem hWeightedBoundProperties hfr hf]
    refine ⟨P.isBoundedOnPolydisc_radiusGaussNorm f hf, ?_⟩
    obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_eq_radiusGaussNorm f hf
    exact ⟨d, by rw [← hd, gaussNormTerm, radiusPow_const]⟩
  · obtain ⟨a, ha, b, hb', hbU, rfl⟩ := hloc.2.2 f hf
    have hAR := hloc.2.1
    have hvb : η.v b = 1 := by
      have hcb := hc.2 b (hAR hb')
      exact le_antisymm hcb.1 (not_lt.mp fun h' => (hcb.2.1 h') hbU)
    have hnb : radiusGaussNorm q η m b = 1 := le_antisymm (P.radiusGaussNorm_le_one b hb') (hvb ▸ P.toFun_le_radiusGaussNorm b hb')
    rw [PushHypotheses.pushedPoint_toFun, P.quotientValue_eq_div hWeightedBoundProperties hfr ha hb' hbU.2.1 rfl, hnb, div_one]
    refine ⟨P.radiusGaussNorm_le_one a ha, ?_⟩
    have e1 : radiusGaussNorm q η m a < 1 ↔ η.v a < 1 :=
      ⟨fun h' => lt_of_le_of_lt (P.toFun_le_radiusGaussNorm a ha) h',
       fun h' => lt_of_le_of_lt (P.radiusGaussNorm_le_max a ha) (max_lt h' P.radius_div_toFun_h_lt_one)⟩
    rw [e1, (hc.2 a (hAR ha)).2]
    constructor
    · intro hn hu
      apply hn
      have hab : a = a / b * b := by field_simp [hbU.2.1]
      rw [hab]
      exact isUnitIn_mul hu hbU
    · intro hn hu
      apply hn
      rw [div_eq_mul_inv]
      exact isUnitIn_mul hu (isUnitIn_inv hbU)
  · obtain ⟨a, ha, b, hb', hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr f
    rw [PushHypotheses.pushedPoint_toFun, ex, P.radiusGaussNorm_eq_toFun_of_isInvariantUnderPolydisc hfix a ha, P.radiusGaussNorm_eq_toFun_of_isInvariantUnderPolydisc hfix b hb', hx, toFun_div_of_support_eq_top htop a b hb0]
  · rw [PushHypotheses.pushedPoint_toFun, P.quotientValue_of_mem hWeightedBoundProperties hfr hf, P.radiusGaussNorm_eq_toFun_of_div_mem f hf hf0 hdf]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
