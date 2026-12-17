import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionExistence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction

theorem exists_extension_of_action {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExt : DeckExtension k p) (hCnt : deckCardinality k p) (hUU : HullDynamics.unitSubgroup.{u} p) (hTay : HullDynamics.taylorExpansion.{u} p)
    (hTop : MaximalExtensionProperties k p) (hSt : chartDatumTaylorExpansion k p .top) (hBlockHom : blockHom k p) : ExistsDeckAction k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y _ hD0 hD F U hUF hinf
  obtain ⟨hUF⟩ := hUF
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK : Y.Kj = U.K' := invariants_eq Y U F hUF (hTop K P v η n t s j hj hv hF hs Y).1
  have hA : actionClosure U.K' (localRestriction η) = U.AA := algebraicClosure_eq Y U F hUF
  have hS := hSt K P v η n t s j hj hv hF hs Y
  have hjac : constantCoeff (jacobian (beta Y.S hj)) ≠ 0 :=
    (hBlockHom K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep).2.1.1
  exact exists_action hUU hTay hK hA hS.2.2 hS.1 hjac hD0 hD hinf
    (hExt K P v η n t s j hj hv hF hs Y hD0) (hCnt K P v η n t s j hj hv hF hs Y hD0 hD)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
