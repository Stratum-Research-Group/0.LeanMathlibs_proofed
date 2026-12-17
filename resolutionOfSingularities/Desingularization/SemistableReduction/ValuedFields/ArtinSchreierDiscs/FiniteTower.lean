import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def ExistsFiniteTower : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β β' w : Fin j → series j P) (r : ℕ),
    0 < j → LargeAction k P → IsTower p r w → (∀ m, IsBounded (β' m) ∧ β m = subst w (β' m)) → AllHomsAgree k β ∅ →
    (∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β' m) = evalAt a' (β' m)) → a = a') →
    ∃ T : Twist j P, T.invariantDomain p T.r = w ∧ T.HasFiniteOrbits p β

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
