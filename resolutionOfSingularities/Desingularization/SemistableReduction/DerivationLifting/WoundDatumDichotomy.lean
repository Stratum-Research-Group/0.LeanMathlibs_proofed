import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.PowerSeriesModelOfFiberSystem
import Desingularization.SemistableReduction.DerivationLifting.PolynomialFamilyOfNotVisible
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull

theorem woundDatumDichotomy {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFlow : ExistsLineFlow k p) (hStart : StartPointExists k p) (hStartBC : StartPointBaseChange k p) (hLeaf : ExistsFiberSystemWithUnitDisplacement k p)
    (hVis : PowerSeriesModelOfVisible k p) (hLift : ExistsLiftToDiscOfContractive k p) (hIndepReductions : HasIndependentReductionsOfWound k p) (hPrim : StartPointSeparablyClosed k p)
    (hSet0 : TangentSettingAtStartExists k p) (hBeta : FormalGaFlowExists k p) (hJD : HasNormPreservingFiberCoordsOfFiberSystem k p) (hCC : ContractionCoeffNormLt k p)
    (hStBC : AffinoidFrames.StateBaseChangeExists k p) (hHull : AffinoidFrames.ExistsHullOver k p) (hAlg4 : AffinoidFrames.ExistsOrthonormalFrameExtending k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p)
    (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) (hUofS : AnalyticFrames.ExistsFrameSettingOfTangentSetting k p) (hConst : AffinoidFrames.ResidueConstant k p) (hS0 : AffinoidFrames.TensorIsometric k p)
    (hApproxSubringOfGaFlow : AnalyticFrames.ApproxSubringWithCurveOfFormalGaFlow k p) (hNonemptySetting : AnalyticFrames.NonemptySettingOfApproxSubringWithCurve k p) (hPreArcExists : AnalyticFrames.PreArcExistsOfBoundedDerivations k p) (hPA : PolyActOfPreArcLargeResidue k p) :
    AffinoidFrames.WoundDatumDichotomy k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t s j hj hfr hsj Y F Δ _ hW
  obtain ⟨W⟩ := hFlow K P v η n t s j hj hη hfr hsj Y
  obtain ⟨y, Ψ, hG⟩ := hLeaf K P v η n t s j hj hη hfr hsj Y W
  obtain ⟨Z⟩ := hStart K P v η n t s j hj hη hfr hsj Y W
  by_cases hv : W.IsVisible
  · right
    obtain ⟨S'⟩ := hVis K P v η n t s j hj hη hfr hsj Y W hv
    obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ hG
    exact existsPowerSeriesModel_of_isFiberSystem_of_independent hJD hStBC hFV (Nat.le_of_succ_le hj) hV hT hη hfr.sep Y.T.big S' Z.E y Ψ
      hG.1 hG.2.1 _ z hz hzind
  · left
    exact hasPolynomialFamily_of_not_isVisible hStartBC hLift hIndepReductions hPrim hSet0 hBeta hCC hHull hAlg4 hFV hFH hUofS hConst hS0 hApproxSubringOfGaFlow
      hNonemptySetting hPreArcExists hPA v η n t s j hj hη hfr hsj Y F Δ hW W hv Z y Ψ hG

end Desingularization.SemistableReduction.ArtinSchreierDiscs
