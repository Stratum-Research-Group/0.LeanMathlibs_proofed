import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.IsometryIntegralCoeffs
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

lemma linearIndependent_const_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (x : V) (hx : x ≠ 0) :
    LinearIndependent F (fun _ : Fin (0 + 1) => x) := by
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact linearIndependent_unique_iff.2 hx

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
