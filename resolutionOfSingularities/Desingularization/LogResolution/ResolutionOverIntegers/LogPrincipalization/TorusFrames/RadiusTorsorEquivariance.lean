import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LevelConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
universe u

namespace RadiusTorsorEquivariance

section
variable {k : Type u} [CommRing k]

theorem faithfulSMul_of_isScalarTower {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] [h : FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective] at h ⊢
  rw [IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp h

end

end RadiusTorsorEquivariance
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
