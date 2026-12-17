import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Hull
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics
variable (k : Type u) [Field k] (p : ℕ)

def standardPropertyDatum : Prop := AffineSemistableModels.IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j) (G : GlobalFrame p j P), LargeAction k P → IsSeparatingBasis k t →
  ∃ β : Fin j → G.O, (∀ m, (β m : series j P) = AffineSemistableModels.beta S hj m) ∧ PropertyDatum k p G β

end Desingularization.SemistableReduction.RegularModels.HullDynamics
