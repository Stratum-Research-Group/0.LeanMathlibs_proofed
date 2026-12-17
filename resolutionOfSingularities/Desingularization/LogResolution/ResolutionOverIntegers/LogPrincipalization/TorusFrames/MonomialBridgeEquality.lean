import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowCenterCondition
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isCoherentIdeal_empty (J : IdealSheaf Λ K) : IsCoherentIdeal (∅ : PointSpace Λ K) J := by
  intro A _ hA
  refine ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, ⟨1, rfl, one_ne_zero⟩, fun R hR => ?_⟩
  exact (hA hR).elim

theorem isHomogeneousIdeal_empty {j : ℕ} (G : TorusGrading Λ K j) (J : IdealSheaf Λ K) : G.IsHomogeneousIdeal (∅ : PointSpace Λ K) J := by
  intro A _ _ hA
  exact ⟨∅, Set.empty_subset _, fun _ h => h.elim, fun R hR => (hA hR).elim⟩
end

end WindowProperty
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
