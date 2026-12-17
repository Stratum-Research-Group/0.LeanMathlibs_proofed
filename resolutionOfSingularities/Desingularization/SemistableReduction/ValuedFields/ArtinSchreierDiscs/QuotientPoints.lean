import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def quotientPoints : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → series j P),
    LargeAction k P → IsQuotient p w → (∀ g : series j P, IsBounded g → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst w g : series j P) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g) ∧
    ∀ z : Fin j → P, IsInDomain z → (∃ a, IsInDomain a ∧ ∀ m, evalAt a (w m) = z m) ∧
      {a | IsInDomain a ∧ ∀ m, evalAt a (w m) = z m}.Finite

def quotientBaseChange : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → series j P)
    (E : FieldExtensionData k P), LargeAction k P → IsQuotient p w → IsQuotient p fun m => map (E.i : P →+* E.Q) (w m)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
