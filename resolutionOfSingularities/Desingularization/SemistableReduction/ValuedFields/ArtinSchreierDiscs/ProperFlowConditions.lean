import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Conductor
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def SatisfiedByAllFlows (X : ∀ {P : Type u} [NormedField P] [Algebra k P] {j : ℕ}, (Fin j → series j P) → Fin j → P →
    (Fin j → MvPowerSeries (Option (Fin j)) P) → Prop) : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (j : ℕ) (β : Fin j → series j P) (i : Fin j)
    (lam : P) (φ : Fin j → MvPowerSeries (Option (Fin j)) P), LargeAction k P → lam ≠ 0 → (∀ m, IsBounded (β m)) →
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β) → (∀ (E : FieldExtensionData k P) (a a' : Fin j → E.Q), IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (E.i : P →+* E.Q) (β m)) = evalAt a' (map (E.i : P →+* E.Q) (β m))) → a = a') →
    IsFlow β i lam φ → X β i lam φ

def LiesOver {P : Type u} [NormedField P] {j : ℕ} (φ : Fin j → MvPowerSeries (Option (Fin j)) P) : Prop :=
  ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ'

def BoundaryGrowthBound : Prop := SatisfiedByAllFlows k fun {P _ _ j} β i lam φ => ∀ (E : FieldExtensionData k P) (b₀ : E.Q) (a : Fin j → E.Q),
  (∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - E.i c‖ = 1) → IsInDomain a →
  (∀ m, evalAt a (map (E.i : P →+* E.Q) (β m)) =
    E.i (constantCoeff (β m)) + if m = i then E.i lam * b₀ else 0) → LiesOver φ

def IsProper : Prop := SatisfiedByAllFlows k fun {P _ _ j} β i lam φ => ¬ LiesOver φ → ∀ ρ : ℝ, ρ < 1 → ∃ r : ℝ, r < 1 ∧
  ∀ (b : P) (a : Fin j → P), ‖b‖ < 1 → (∀ m, ‖a m‖ ≤ ρ) →
    (∀ m, evalAt a (β m) = constantCoeff (β m) + if m = i then lam * b else 0) → ‖b‖ ≤ r

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
