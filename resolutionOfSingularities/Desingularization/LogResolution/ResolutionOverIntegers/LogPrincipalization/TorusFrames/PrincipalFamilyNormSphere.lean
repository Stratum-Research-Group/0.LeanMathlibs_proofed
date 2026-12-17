import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Set Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels Desingularization.Patching
universe u

namespace MonomialBoundedness
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {F : EquivariantBoundaryVariety Λ K 0}

theorem isMonomiallyBoundedAt_iff_isDominatedByMonomials (s : StableModel F) (J : IdealSheaf Λ K) (w : NormSphere F) : IsMonomiallyBoundedAt s J w ↔ IsDominatedByMonomials F s.1 J w.1 := by
  constructor
  · rintro ⟨R, ⟨hR, hg⟩, hc, hT⟩
    exact ⟨R, hR, hg, hc, hT⟩
  · rintro ⟨R, hR, hg, hc, hT⟩
    exact ⟨R, ⟨hR, hg⟩, hc, hT⟩

end MonomialBoundedness

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
