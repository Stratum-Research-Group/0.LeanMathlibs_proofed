import Foliation.AllRanks.Local.TerminalCase.LevelNormIntegralityUnconditional
import Foliation.AllRanks.Local.TerminalCase.TerminalFrameExists
import Foliation.AllRanks.Local.TerminalCase.BaseChartLevelZero
import Foliation.AllRanks.Local.TerminalCase.TowerRescaling
import Foliation.AllRanks.Local.TerminalCase.StableLatticesForFrame
import Foliation.AllRanks.Local.TerminalCase.StableGradedLatticeExistence

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator Local.Statement TerminalCase TerminalTower Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem l4_L5St (K : IntermediateField k Ω) (F : MonomialFrame K) : LatticeBasisIntegral K F :=
  tauBasis_integral_bracketClosed_of_tauIsNorm K F (tau_isNorm K F)

theorem l4_D1St (K : IntermediateField k Ω) (F : MonomialFrame K) : TerminalFrameExists K F :=
  exists_frame_of_tauIsNorm_of_tauInvariant K F (tau_isNorm K F) (tau_invariant K F)

theorem l4_D6St (K : IntermediateField k Ω) (F : MonomialFrame K) : ScaledFrameIsTowerData K F :=
  exists_rescaledDerivationData_of_frame_of_tauIsNorm K F (tau_isNorm K F)

theorem l4_D6R0St (K : IntermediateField k Ω) (F : MonomialFrame K) : BaseChartExists K F :=
  baseChartLevelZero_of_towerRescaling K F (towerRescaling_holds K F)

theorem l4_D7St (K : IntermediateField k Ω) (F : MonomialFrame K) : RefinedBasesIntegral K F :=
  connectionMatricesIntegral K F (l4_L5St K F)

theorem l4_D7LatSt (K : IntermediateField k Ω) (F : MonomialFrame K) : StableLatticesExist K F :=
  stableLatticesWithHomogeneousBases K F (l4_L5St K F) (connection_level_ge_tau K F) (exists_stableGradedLattice K F)
    (l4_L4St K F)

end Foliation.AllRanks.Local.TerminalCase
