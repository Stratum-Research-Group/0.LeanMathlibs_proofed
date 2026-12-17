import Desingularization.SemistableReduction.FunctionFieldModels.ValuationSubalgebraDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace StalkSubalgebras

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x).toRingHom (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x).surjective

end StalkSubalgebras

end Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
