import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.FunctionFieldModels.StalkImages
import Mathlib.RingTheory.Valuation.LocalSubring
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

namespace StalkImage

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.LogResolution.SchemeModels.FunctionFieldModel S k K)

instance instIsLocalRingStalkImage (x : S) : IsLocalRing (M.stalkImage x) :=
  IsLocalRing.of_surjective' (Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkEquivStalkImage M x).toRingHom (Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkEquivStalkImage M x).surjective

end StalkImage

end Desingularization.LogResolution.SchemeModels
