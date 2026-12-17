import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames
variable (k : Type u) [Field k] (p : ℕ)

def InitialCoordsPBasis : Prop := ForallFlatLevel k p fun {_ P _ _ _ _ _ η _ t j hj} _ Y => ∃ tt : Fin (j + 1) → Y.T.K',
  (∀ m, (tt m : P) = η (t (Fin.castLE hj m))) ∧ (∀ m, Y.tay' (tt m) = Y.β' m) ∧
  ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p

end Desingularization.SemistableReduction.ArtinSchreierDiscs
