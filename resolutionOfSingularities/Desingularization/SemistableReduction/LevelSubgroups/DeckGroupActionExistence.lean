import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.InducedAdmissibleAutomorphisms
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction

theorem existsDeckGroupAction_of_deckExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExt : ExistsDeckExtension k p) (hCnt : DeckValuesCharacterizeSameFiberNorm k p) (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hTay : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)
    (hTop : FullLevelProperties k p) (hSt : LevelTaylorProperties k p .top) (hFiberNormHomogeneity : FiberNormHomogeneity k p) : ExistsDeckGroupAction k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y _ hD0 hD F U hUF hinf
  obtain ⟨hUF⟩ := hUF
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK : Y.Kj = U.K' := levelField_eq_coeffField Y U F hUF (hTop K P v η n t s j hj hv hF hs Y).1
  have hA : combinationClosure U.K' (valueSubring η) = U.AA := combinationClosure_eq_affinoidRing Y U F hUF
  have hS := hSt K P v η n t s j hj hv hF hs Y
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0 :=
    (hFiberNormHomogeneity K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep).2.1.1
  exact exists_deckGroupAction_correspondsToDecks hUU hTay hK hA hS.2.2 hS.1 hjac hD0 hD hinf
    (hExt K P v η n t s j hj hv hF hs Y hD0) (hCnt K P v η n t s j hj hv hF hs Y hD0 hD)

end Desingularization.SemistableReduction.AnalyticFrames
