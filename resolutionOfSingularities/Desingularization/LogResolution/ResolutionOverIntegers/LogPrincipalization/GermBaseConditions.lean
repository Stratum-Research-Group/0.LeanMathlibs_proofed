import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction

universe u

section
variable {k K K₁ K₂ : Type u} [CommRing k] [Field K] [Field K₁] [Field K₂] [Algebra k K] [Algebra k K₁] [Algebra k K₂]
  [Algebra K K₁] [Algebra K K₂] [Algebra K₁ K₂] [IsScalarTower k K K₁] [IsScalarTower k K K₂] [IsScalarTower k K₁ K₂]
  [IsScalarTower K K₁ K₂]

theorem algebraMap_toAlgHom_eq (a : K) : algebraMap K₁ K₂ (IsScalarTower.toAlgHom k K K₁ a) = IsScalarTower.toAlgHom k K K₂ a := by
  simp only [IsScalarTower.coe_toAlgHom']
  exact (IsScalarTower.algebraMap_apply K K₁ K₂ a).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
