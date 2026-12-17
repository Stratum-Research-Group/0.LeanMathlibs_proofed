import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.NormBoundOnTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace IdealNormBounds
variable {Λ : Type u} [CommRing Λ] {K K₂ : Type u} [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem pullToExtension_subset {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ X, J R ⊆ R) (R' : Subalgebra Λ K₂) :
    pullToExtension (K' := K₂) X J R' ⊆ R' := by
  intro x hx
  refine EmptyNormSphere.mem_of_mem_spanIn ?_ hx
  rintro _ ⟨f, ⟨R0, hR0, hdom, hf⟩, rfl⟩
  exact hdom.1 (hJ R0 hR0 hf)

end IdealNormBounds

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
