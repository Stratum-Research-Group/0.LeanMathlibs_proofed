import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.FreeAbelianSubgroup
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisLast (r c : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := (0, 0, 1)

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddle (r : ℕ) {c : ℕ} (j : Fin c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := (0, Pi.single j 1, 0)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
