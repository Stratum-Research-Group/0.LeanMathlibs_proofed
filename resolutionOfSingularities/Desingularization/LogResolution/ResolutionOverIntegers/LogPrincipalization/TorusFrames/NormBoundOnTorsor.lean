import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace BaseDomination
variable {Λ : Type u} [CommRing Λ] {K K₂ : Type u} [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem dominates_comapBase {R' R'' : Subalgebra Λ K₂} (h : Dominates R' R'') :
    Dominates (comapBase (K := K) R') (comapBase (K := K) R'') := by
  refine ⟨fun f hf => h.1 hf, fun f hf => ?_⟩
  obtain ⟨hf1, hn⟩ := hf
  have h2 := h.2 ⟨hf1, fun hu' => hn (TorusFrameDescent.isUnitIn_comapBase_iff.2 hu')⟩
  exact ⟨h.1 hf1, fun hu => h2.2 (TorusFrameDescent.isUnitIn_comapBase_iff.1 hu)⟩

end BaseDomination

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
