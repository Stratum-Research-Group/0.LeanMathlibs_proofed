import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FractionRepresentation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u
section
variable {Λ KY : Type u} [CommRing Λ] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]

theorem projectiveChart_le_localizationAt {M : ℕ} (s : Fin (M + 1) → KY) (a : Fin (M + 1)) (P : Ideal (projectiveChart (k := Λ) s a)) :
    projectiveChart (k := Λ) s a ≤ localizationAt (projectiveChart (k := Λ) s a) P := le_localizationAt P

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation
