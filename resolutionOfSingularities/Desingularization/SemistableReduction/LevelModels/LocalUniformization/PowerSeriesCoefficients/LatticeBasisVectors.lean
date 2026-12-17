import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FreeAbelianSubgroup
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit

def basisLast (r c : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := (0, 0, 1)

def basisMiddle (r : ℕ) {c : ℕ} (j : Fin c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := (0, Pi.single j 1, 0)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
