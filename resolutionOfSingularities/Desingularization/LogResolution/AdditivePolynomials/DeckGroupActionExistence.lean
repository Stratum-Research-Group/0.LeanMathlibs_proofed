import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.DeckGroupCorrespondence
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

theorem existsDeckGroupActionOfInfinite {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExt : ExistsDeckExtensionToLevelField k p) (hCnt : DeckValuesEqualSameBlock k p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p)
    (hTop : WholeLevelProperties k p) (hSt : TaylorProperties k p .top) (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) : ExistsDeckGroupActionOfInfinite k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hsF heF hkap _ hD0 hD F U hUF hinf
  obtain ⟨hUF⟩ := hUF
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK : Y.Kj = U.K' :=
    coeffField_eq_of_builtFrom Y U F hUF (hTop K P v G η n t s e' j hj hv hF hs Y hsF heF hkap).1
  have hA : combinationClosure U.K' (rangeSubring η) = U.AA := combinationClosure_eq_adjoinRangeClosure Y U F hUF
  have hS := hSt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0 :=
    (hFiberNormHomogeneity K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)).2.1.1
  exact exists_corresponding_deckGroupAction hUU hTay hK hA hS.2.2 hS.1 hjac hD0 hD hinf
    (hExt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap hD0)
    (hCnt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap hD0 hD)

end Desingularization.LogResolution.AnalyticFrames
