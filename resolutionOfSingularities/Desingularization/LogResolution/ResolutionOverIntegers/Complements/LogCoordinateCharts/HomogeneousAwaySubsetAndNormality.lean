import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ]

def RegularLocalIsNormal : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] (R : Subalgebra Λ K) (n : ℕ) (x : Fin n → K),
  (∀ z : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ z = a / b) → IsLocalSubalgebra R → IsNoetherianRing R → (∀ i, x i ∈ R) → nonUnitsIn R = spanIn R (Set.range x) →
  ringKrullDim R = ((n : ℕ) : WithBot ℕ∞) → IsNormal R

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
