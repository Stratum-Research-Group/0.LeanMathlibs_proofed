import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace StalkSubalgebras

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x).toRingHom (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x).surjective

end StalkSubalgebras

end Desingularization.SemistableReduction.SchemeModels
