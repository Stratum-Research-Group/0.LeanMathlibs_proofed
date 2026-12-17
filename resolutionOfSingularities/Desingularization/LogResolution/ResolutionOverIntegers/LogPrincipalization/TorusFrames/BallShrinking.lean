import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace ChartLiftComposition
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_singleton_subset {R : Subalgebra Λ K} {m : K} (hm : m ∈ R) : spanIn R {m} ⊆ (R : Set K) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact R.mul_mem a.2 hm

end ChartLiftComposition

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
