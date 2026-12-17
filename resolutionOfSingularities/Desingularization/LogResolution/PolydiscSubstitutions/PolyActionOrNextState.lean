import Desingularization.LogResolution.PolydiscSubstitutions.TangentModelOfVisible
import Desingularization.LogResolution.PolydiscSubstitutions.PolyActionOfNotVisible
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

theorem polyActOrNextState_of_existsFlow {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFlow : ExistsFlow k p) (hStart : ExistsTaylorChart k p) (hStartBC : ExistsTaylorChartBaseChange k p) (hLeaf : ExistsGoodFiberSystem k p)
    (hVis : NonemptyTangentModelDataOfVisible k p) (hLift : ExistsLiftOfCentred k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hPrim : CoeffFieldSeparablyClosedInResidue k p)
    (hSet0 : ExistsCompatibleSetting k p) (hBeta : ExistsNormalFormSeriesOfNotVisible k p) (hJD : NormDetectingFibersDescent k p) (hCC : ContractionHigherCoeffNormLt k p)
    (hStBC : DeckTransformations.StateBaseChangeExists k p) (hHull : DeckTransformations.ExistsHull k p) (hAlg4 : DeckTransformations.OrthonormalFrameExtension k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hFH : FiberSystems.FiberSystemHomogeneous k) (hUofS : AnalyticFrames.ExistsFramedSeriesSettingOfSetting k p) (hConst : DeckTransformations.ResidueClassesConstant k p) (hS0 : DeckTransformations.TensorFrobeniusIsometric k p)
    (hExistsCurve : AnalyticFrames.ExistsCurveOfFormalFlow k p) (hStableActionFamily : AnalyticFrames.StableActionImpliesFamily k p) (hArcDatumOfBoundedDerivations : AnalyticFrames.ArcDatumOfPFiniteOfBoundedDerivations k p) (hPA : PolyActOfArcDatumCardinality k p)
    (hH3L : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstantAtFlowStartOfWound k p) (hH3D : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstantOfRelativePBasis k p) :
    DeckTransformations.PolyActOrNextState k p := by
  intro K P _ _ _ _ _ v G η hvff hthick hη hSm n t s e' j hj hfr hsj Y F Δ hsF heF hkap hO hW
  obtain ⟨W⟩ := hFlow K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap
  obtain ⟨y, Ψ, hG⟩ := hLeaf K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  obtain ⟨Z⟩ := hStart K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ :=
    (hFV K P (n - j) (baseSubfield k t j) y η Ψ Y.T.big hG.1 hG.2.1 hSm).1 Z.E.Q Z.E.i Z.E.iso
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z (n - j) Ψ₂ hF₂.ctr
  have hr : (⇑Ψ₂) = fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := funext hΨ₂
  have hl' : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l := by
    rw [← hr]
    exact hl
  have hH3 := hH3L K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hO hW W Z y Ψ l hG hl'
  rw [hsF, heF] at hH3
  by_cases hv : W.IsVisible
  · right
    obtain ⟨S'⟩ := hVis K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W hv
    obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ hG
    exact existsTangentModelState_of_visible hJD hStBC hFV hH3D (Nat.le_of_succ_le hj) hfr hsj hη hSm Y.T.big S' Z.E y Ψ
      hG.1 hG.2.1 hH3 _ z hz hzind
  · left
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.polynomialActionTransfer k K p v
      (polyAct_of_not_visible hStartBC hLift hIndepReductions hPrim hSet0 hBeta hCC hHull hAlg4 hFV hFH hUofS hConst hS0 hExistsCurve
        hStableActionFamily hArcDatumOfBoundedDerivations hPA v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W hv Z y Ψ hG hH3)

end Desingularization.LogResolution.ArtinSchreierFlows
