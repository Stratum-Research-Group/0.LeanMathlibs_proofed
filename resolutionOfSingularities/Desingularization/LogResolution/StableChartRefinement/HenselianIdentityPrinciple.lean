import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselOverconvergence
universe u
namespace Desingularization.LogResolution.PushedBall
namespace HenselLifting
open Desingularization.HenselianFunctions.HenselLemma

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

noncomputable abbrev unitBallSubring (F : Type u) [NormedField F] [IsUltrametricDist F] : Subring F :=
  (NormedField.valuation (K := F)).integer

noncomputable abbrev openUnitBallIdeal (F : Type u) [NormedField F] [IsUltrametricDist F] : Ideal (unitBallSubring F) :=
  Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal (NormedField.valuation (K := F))

theorem mem_unitBallSubring {x : F} : x ∈ unitBallSubring F ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem mem_openUnitBallIdeal {x : unitBallSubring F} : x ∈ openUnitBallIdeal F ↔ ‖(x : F)‖ < 1 := Iff.rfl

theorem one_notMem_openUnitBallIdeal : (1 : unitBallSubring F) ∉ openUnitBallIdeal F := by simp [mem_openUnitBallIdeal]

end HenselLifting
end Desingularization.LogResolution.PushedBall
