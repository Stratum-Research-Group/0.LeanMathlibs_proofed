import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.UntiltPointRestrictionMap
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.restrictUntiltPoint (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K where
  ξ := P'.ξ
  dist := P'.dist
  R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P'.R
  η := P'.η.comp (AlgHom.codRestrict ((IsScalarTower.toAlgHom k K K').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P'.R).val) P'.R
    (fun x => x.2))
  ker := by
    intro x
    rw [AlgHom.comp_apply, P'.ker]
    exact not_congr (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.isUnitIn_comapBase_iff (R' := P'.R) (x := (x : K))).symm
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.UntiltPointRestrictionMap
