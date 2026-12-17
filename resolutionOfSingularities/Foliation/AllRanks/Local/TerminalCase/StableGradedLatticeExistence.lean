import Foliation.AllRanks.Local.TerminalCase.ConnectionStableGenerators
import Foliation.AllRanks.Local.TerminalTower.Proposition
namespace Foliation.AllRanks.Local.TerminalCase end Foliation.AllRanks.Local.TerminalCase

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers TerminalCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.TerminalCase.exists_stableGradedLattice_of_chartRefinement (K : IntermediateField k Ω) (F : MonomialFrame K) (hP2 : Statement.ExistsThickTowerForRescaledDerivations K F) : Statement.ExistsStableLatticeForFlatConnection K F := by
  intro hstd ρ q Ξ _ _ deg χ gam D0 c B h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, hL2, -⟩ := allStatements_of_std K F hstd
  obtain ⟨Gen0, hKa, he, hst⟩ := exists_connectionStable_generators hstd hP2 gam D0 c B
    (fun j => ⟨(h1 j).1, (h1 j).2.1, (h1 j).2.2.1⟩) h2 h3 h4 h5 h8
  exact exists_galoisStable_graded_lattice_of_connectionStable_span hstd hL1 hL2 deg χ gam D0 B h1 h2 h6 h7 Gen0 hKa he hst

theorem _root_.Foliation.AllRanks.Local.TerminalCase.exists_stableGradedLattice (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.ExistsStableLatticeForFlatConnection K F :=
  exists_stableGradedLattice_of_chartRefinement K F (TerminalTower.terminalTower_normalForm K F)

end Foliation.AllRanks.Local.GoodLocus
