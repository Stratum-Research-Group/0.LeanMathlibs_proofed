import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlgebraicityOfAlgClosure
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem isConnectedAt_ambient {p : ℕ} (hAm : amalgamation.{u}) (hCl : algebraicClosure.{u})
    (Cond : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], Prop)
    (hered : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M),
      Cond C → @Cond C₁ _ (normedSubalgebra C₁))
    (one : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], BaseData p C → Cond C →
      ∀ a : M, IsConnectedAt C (analyticRing C M {a}))
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : BaseData p C) (hc : Cond C) : IsConnectedAt C M := by
  refine isConnectedAt_of_fg fun s => ?_
  let e : Fin s.card → M := fun i => (s.equivFin.symm i : M)
  refine isConnectedAt_mono hAm ?_ (isConnected_tower hAm hCl Cond (fun C _ _ C₁ h => hered C C₁ h) one s.card C hC hc e)
  intro x hx
  have hs : (s : Set M) ⊆ Set.range e := by
    intro y hy
    exact ⟨s.equivFin ⟨y, hy⟩, by simp [e]⟩
  have hx' : x ∈ IntermediateField.adjoin C (Set.range e) :=
    IntermediateField.adjoin.mono _ _ _ hs hx
  rw [mem_algClosureIn]
  exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (Set.range e)) (A := M) ⟨x, hx'⟩

def immersion (C : Type u) [NormedField C] [NormedAlgebra C M] : Prop :=
  ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isImmediate_of_le {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (h : immersion (M := M) C) : @immersion M _ C₁ _ (normedSubalgebra C₁) := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨algebraMap C C₁ c, hc⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isImmediate_self {p : ℕ} (hOne : IsOneMinusConnected.{u} p) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : BaseData p C) (h : immersion (M := M) C) (a : M) : IsConnectedAt C (analyticRing C M {a}) := by
  refine hOne C (analyticRing C M {a}) ⟨a, mem_algClosureIn_self a⟩ hC (Or.inr fun x hx => ?_) (isAlgebraic_algClosureIn a)
  have hx' : (x : M) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨c, hc⟩ := h x hx'
  exact ⟨c, hc⟩

theorem isConnectedAt_of_immediate {p : ℕ} (hOne : IsOneMinusConnected.{u} p) (hAm : amalgamation.{u}) (hCl : algebraicClosure.{u})
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : BaseData p C) (h : immersion (M := M) C) :
    IsConnectedAt C M :=
  isConnectedAt_ambient hAm hCl (fun C _ _ => immersion (M := M) C) (fun C _ _ C₁ hc => isImmediate_of_le C₁ hc)
    (fun C _ _ hC hc a => isImmediate_self hOne hC hc a) hC h

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
