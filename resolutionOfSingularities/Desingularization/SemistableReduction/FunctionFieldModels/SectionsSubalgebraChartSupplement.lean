import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem stalkSubalgebra_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.spec (sectionsSubalgebra M U (genericPoint_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ _root_.Desingularization.LogRegularModels.spec (sectionsSubalgebra M U (genericPoint_mem hz)) →
      M.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.spec (sectionsSubalgebra M U (genericPoint_mem hx)) := by rintro z hz rfl h; exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, _root_.Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkSubalgebra_fromSpec_eq_localization M hU _ hy⟩

end
end SectionSubalgebras

end Desingularization.SemistableReduction.SchemeModels

