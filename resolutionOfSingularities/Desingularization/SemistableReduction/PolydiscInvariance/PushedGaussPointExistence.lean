import Desingularization.SemistableReduction.PolydiscInvariance.PushedPointBounds
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem pushedGaussPointExists (k : Type u) [Field k] (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hBase : SubalgebraSpectrumProperties k) : PushedGaussPointExists k := by
  intro K _ _ σ _ q x ε η A R₀ h hb htop hfr hR hc hh hkeep m hm hmh
  have hloc := hBase.spec_iff.1 hR
  have P : PushData q η A h m := ⟨hb.1, htop, fun f hf => (hc.2 f (hloc.2.1 hf)).1, hh, hkeep, hm, hmh⟩
  refine ⟨P.pushedPoint hWeightedBoundProperties hfr, ⟨rfl, fun f hf => ?_⟩, ⟨fun _ _ => trivial, fun f hf => ?_⟩, P.isInvariantUnderPolydisc_pushedPoint hWeightedBoundProperties hA hB hb hfr,
    fun f hf0 hfix => ?_, fun f hf hf0 hdf => ?_⟩
  · rw [PushData.pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf]
    refine ⟨P.isBoundedOnPolydisc_gaussNormAtRadius f hf, ?_⟩
    obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_eq_gaussNormAtRadius f hf
    exact ⟨d, by rw [← hd, gaussNormTerm, radiusPow_const]⟩
  · obtain ⟨a, ha, b, hb', hbU, rfl⟩ := hloc.2.2 f hf
    have hAR := hloc.2.1
    have hvb : η.v b = 1 := by
      have hcb := hc.2 b (hAR hb')
      exact le_antisymm hcb.1 (not_lt.mp fun h' => (hcb.2.1 h') hbU)
    have hnb : gaussNormAtRadius q η m b = 1 := le_antisymm (P.gaussNormAtRadius_le_one b hb') (hvb ▸ P.toFun_le_gaussNormAtRadius b hb')
    rw [PushData.pushedPoint_toFun, P.valueOfFraction_eq_div hWeightedBoundProperties hfr ha hb' hbU.2.1 rfl, hnb, div_one]
    refine ⟨P.gaussNormAtRadius_le_one a ha, ?_⟩
    have e1 : gaussNormAtRadius q η m a < 1 ↔ η.v a < 1 :=
      ⟨fun h' => lt_of_le_of_lt (P.toFun_le_gaussNormAtRadius a ha) h',
       fun h' => lt_of_le_of_lt (P.gaussNormAtRadius_le_max a ha) (max_lt h' P.radius_div_toFun_lt_one)⟩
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
  · obtain ⟨a, ha, b, hb', hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr f
    rw [PushData.pushedPoint_toFun, ex, P.gaussNormAtRadius_eq_toFun_of_isInvariantUnderPolydisc hfix a ha, P.gaussNormAtRadius_eq_toFun_of_isInvariantUnderPolydisc hfix b hb', hx, toFun_div_of_ring_eq_top htop a b hb0]
  · rw [PushData.pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf, P.gaussNormAtRadius_eq_toFun_of_div_mem f hf hf0 hdf]

end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
