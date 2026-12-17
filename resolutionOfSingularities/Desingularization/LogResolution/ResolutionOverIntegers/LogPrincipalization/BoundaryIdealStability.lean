import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LastCoordinateStability
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
open Classical
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem v_eq_one_of_v_sub_one_lt_one (c : O) (hc : V.v (c - 1) < 1) : V.v c = 1 := by
  have e : c = 1 + (c - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc), map_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
