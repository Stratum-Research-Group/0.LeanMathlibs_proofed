import Foliation.AllRanks.Local.TerminalTower.SplittingSteps
import Foliation.AllRanks.Local.TerminalTower.LieDerivativeBound

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.AllRanks.Local.TerminalTower

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sharpSplittingEstimates (K : IntermediateField k Ω) (F : MonomialFrame K) : SharpSplittingEstimates K F :=
  sharpSplittingEstimates_of_perturbation K F (fun S => lieNextBoundPerturbation F S)

end Foliation.AllRanks.Local.TerminalTower
