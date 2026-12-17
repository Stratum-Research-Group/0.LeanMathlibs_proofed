import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras

section
variable {S : Scheme.{u}} [IsIntegral S]

end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem mem_sectionsSubalgebra {U : S.Opens} {hη : genericPoint S ∈ U} {y : K} : y ∈ _root_.Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη ↔ ∃ a, _root_.Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M U hη a = y := Iff.rfl

end SectionSubalgebras

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

end
end SectionSubalgebras
end Desingularization.SemistableReduction.SchemeModels

