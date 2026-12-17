import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def algebraicClosure : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] (C C' : Subfield M),
    IsAlgClosed C → (C' : Set M) = closure (C : Set M) → IsAlgClosed C'

def ambientAlgebraicClosure : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N], ∃ (S : Type u) (_ : NormedField S)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsAlgClosed S) (f : N →+* S), ∀ x, ‖f x‖ = ‖x‖

def amalgamation : Prop :=
  ∀ (N N₁ N₂ : Type u) [NormedField N] [NormedField N₁] [NormedField N₂] [IsUltrametricDist N₁]
    [IsUltrametricDist N₂] (g₁ : N →+* N₁) (g₂ : N →+* N₂), (∀ x, ‖g₁ x‖ = ‖x‖ ∧ ‖g₂ x‖ = ‖x‖) →
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (f₁ : N₁ →+* S) (f₂ : N₂ →+* S), (∀ x, ‖f₁ x‖ = ‖x‖) ∧ (∀ x, ‖f₂ x‖ = ‖x‖) ∧
      f₁.comp g₁ = f₂.comp g₂

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
