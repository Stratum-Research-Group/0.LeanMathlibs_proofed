import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs
variable (k : Type u) [Field k] (p : ℕ)

def ExistsHomogeneousPolydisc : Prop := AffinoidFrames.ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : PowerSeriesModel p η t j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingTranscendenceBasis k t →
  ∃ β : Fin j → G.O, (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = AffinoidFrames.baseMap S hj m) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β

end Desingularization.SemistableReduction.UniversalPolydiscs
