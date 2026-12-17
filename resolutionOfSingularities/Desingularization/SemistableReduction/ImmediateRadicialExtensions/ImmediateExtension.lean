import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgebraicAdjoinRelativeClosure
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem isConnectedTensorSpectrum_ambient_of_hereditary {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u})
    (Cond : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], Prop)
    (hered : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M),
      Cond C → @Cond C₁ _ (normedAlgebraIntermediateField C₁))
    (one : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], IsCompleteAlgClosedBase p C → Cond C →
      ∀ a : M, IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M {a}))
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (hc : Cond C) : IsConnectedTensorSpectrum C M := by
  refine isConnected_tensorSpectrum_of_adjoinFinset fun s => ?_
  let e : Fin s.card → M := fun i => (s.equivFin.symm i : M)
  refine isConnectedTensorSpectrum_of_le hAm ?_ (isConnectedTensorSpectrum_relativeAlgebraicClosure_range hAm hCl Cond (fun C _ _ C₁ h => hered C C₁ h) one s.card C hC hc e)
  intro x hx
  have hs : (s : Set M) ⊆ Set.range e := by
    intro y hy
    exact ⟨s.equivFin ⟨y, hy⟩, by simp [e]⟩
  have hx' : x ∈ IntermediateField.adjoin C (Set.range e) :=
    IntermediateField.adjoin.mono _ _ _ hs hx
  rw [mem_relativeAlgebraicClosure_iff]
  exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (Set.range e)) (A := M) ⟨x, hx'⟩

def IsImmediate (C : Type u) [NormedField C] [NormedAlgebra C M] : Prop :=
  ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isImmediate_intermediateField {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (h : IsImmediate (M := M) C) : @IsImmediate M _ C₁ _ (normedAlgebraIntermediateField C₁) := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨algebraMap C C₁ c, hc⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isConnectedTensorSpectrum_singleton_of_isImmediate {p : ℕ} (hOne : ConnAtOfSimpleAlgebraic.{u} p) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : IsCompleteAlgClosedBase p C) (h : IsImmediate (M := M) C) (a : M) : IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M {a}) := by
  refine hOne C (relativeAlgebraicClosure C M {a}) ⟨a, mem_relativeAlgebraicClosure_singleton_self a⟩ hC (Or.inr fun x hx => ?_) (isAlgebraic_adjoin_singleton_relativeAlgebraicClosure a)
  have hx' : (x : M) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨c, hc⟩ := h x hx'
  exact ⟨c, hc⟩

theorem isConnectedTensorSpectrum_of_isImmediate {p : ℕ} (hOne : ConnAtOfSimpleAlgebraic.{u} p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u})
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (h : IsImmediate (M := M) C) :
    IsConnectedTensorSpectrum C M :=
  isConnectedTensorSpectrum_ambient_of_hereditary hAm hCl (fun C _ _ => IsImmediate (M := M) C) (fun C _ _ C₁ hc => isImmediate_intermediateField C₁ hc)
    (fun C _ _ hC hc a => isConnectedTensorSpectrum_singleton_of_isImmediate hOne hC hc a) hC h

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
