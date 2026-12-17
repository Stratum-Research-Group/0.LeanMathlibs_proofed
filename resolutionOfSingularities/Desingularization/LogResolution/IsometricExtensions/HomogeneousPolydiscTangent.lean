import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems
variable (k : Type u) [Field k] (p : ℕ)

def TangentIsHomogeneousPolydisc : Prop := DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t →
  ∃ β : Fin j → G.O, (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = DeckTransformations.baseMap S hj m) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β

end Desingularization.LogResolution.FiberSystems
