import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

def IsRegularWithParameter (R : Subalgebra Λ KY) (x : KY) : Prop :=
  ∃ _ : IsRegularLocalRing ↥R, ∃ hx : x ∈ R, x ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters ![(⟨x, hx⟩ : ↥R)]
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
