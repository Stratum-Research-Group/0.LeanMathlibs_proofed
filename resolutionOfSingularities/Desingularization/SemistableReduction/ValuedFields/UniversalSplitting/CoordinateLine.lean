import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.Visibility
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.Invisibility
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer

theorem coordinateLineDomain_of_existsSemistableReduction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFlow : ExistsFlow k p) (hStart : ExistsInitialData k p) (hStartBC : initialDataBaseChange k p) (hLeaf : leafFiber k p)
    (hVis : VisibleChartPredatum k p) (hLift : liftSeries k p) (hJacobian : JacobianHypothesis k p) (hPrim : PrimitiveSeries k p)
    (hExistsReductionSetting : ExistsReductionSetting k p) (hBeta : ExistsExponent k p) (hJD : IdealDescends k p) (hCC : FiberConnectedComponents k p)
    (hStBC : AffineSemistableModels.StandardBaseChange k p) (hHull : AffineSemistableModels.ConvexHullProperty k p) (hAlg4 : AffineSemistableModels.ChartAlgebra k p) (hFV : HullDynamics.fiberVolume k p)
    (hFH : HullDynamics.fiberHom k) (hUofS : AnalyticFrame.ofLiftedReductionData k p) (hConst : AffineSemistableModels.ConstantExtension k p) (hS0 : AffineSemistableModels.TensorProductStable k p)
    (hCurveActionData : AnalyticFrame.curveActionDataOfEquivariant k p) (hOrthBasisData : AnalyticFrame.orthogonalBasisDataOfCurveAction k p) (hSemistableReduction : AnalyticFrame.ExistsSemistableReduction k p) (hPA : NormalizedPreArcToAction k p) :
    AffineSemistableModels.CoordinateLineDomain k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t s j hj hfr hsj Y F Δ _ hW
  obtain ⟨W⟩ := hFlow K P v η n t s j hj hη hfr hsj Y
  obtain ⟨y, Ψ, hG⟩ := hLeaf K P v η n t s j hj hη hfr hsj Y W
  obtain ⟨Z⟩ := hStart K P v η n t s j hj hη hfr hsj Y W
  by_cases hv : W.IsVisible
  · right
    obtain ⟨S'⟩ := hVis K P v η n t s j hj hη hfr hsj Y W hv
    obtain ⟨z, hz, hzind⟩ := hJacobian K P v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ hG
    exact visible_iff hJD hStBC hFV (Nat.le_of_succ_le hj) hV hT hη hfr.sep Y.T.big S' Z.E y Ψ
      hG.1 hG.2.1 _ z hz hzind
  · left
    exact invisible_smul hStartBC hLift hJacobian hPrim hExistsReductionSetting hBeta hCC hHull hAlg4 hFV hFH hUofS hConst hS0
      hCurveActionData hOrthBasisData hSemistableReduction hPA v η n t s j hj hη hfr hsj Y F Δ hW W hv Z y Ψ hG

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
