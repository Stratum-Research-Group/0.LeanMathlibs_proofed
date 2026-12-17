import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RelativeAlgebraicClosure
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
attribute [local instance] normedAlgebraIntermediateField
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_relativeAlgebraicClosure_singleton_self {C : Type u} [NormedField C] [NormedAlgebra C M] (a : M) : a ∈ relativeAlgebraicClosure C M {a} := by
  rw [mem_relativeAlgebraicClosure_iff]
  have h := isAlgebraic_algebraMap (R := IntermediateField.adjoin C {a}) (A := M)
    ⟨a, IntermediateField.mem_adjoin_simple_self C a⟩
  exact h

omit [CompleteSpace M] [IsAlgClosed M] in
theorem relativeAlgebraicClosure_mono {C : Type u} [NormedField C] [NormedAlgebra C M] {S T : Set M}
    (h : IntermediateField.adjoin C S ≤ IntermediateField.adjoin C T) : relativeAlgebraicClosure C M S ≤ relativeAlgebraicClosure C M T := by
  intro x hx
  rw [mem_relativeAlgebraicClosure_iff, isAlgebraic_intermediateField_iff_toSubfield] at hx ⊢
  exact isAlgebraic_of_subfield_le (fun y hy => h hy) hx

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_adjoin_of_mem_base {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (T : Set M) {y : M} (hy : y ∈ C₁) :
    y ∈ IntermediateField.adjoin C₁ T :=
  (IntermediateField.adjoin C₁ T).algebraMap_mem ⟨y, hy⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_relativeAlgebraicClosure_of_adjoin_le {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (S T : Set M) (hST : IntermediateField.adjoin C S ≤
      (IntermediateField.adjoin C₁ T).restrictScalars C) {x : M} (hx : x ∈ relativeAlgebraicClosure C M S) :
    x ∈ relativeAlgebraicClosure C₁ M T := by
  rw [mem_relativeAlgebraicClosure_iff, isAlgebraic_intermediateField_iff_toSubfield] at hx ⊢
  exact isAlgebraic_of_subfield_le (fun y hy => hST hy) hx

omit [CompleteSpace M] [IsAlgClosed M] in
theorem adjoin_range_le_adjoin_tail_restrictScalars {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    {m : ℕ} (a : Fin (m + 1) → M) (h0 : a 0 ∈ C₁) :
    IntermediateField.adjoin C (Set.range a) ≤
      (IntermediateField.adjoin C₁ (Set.range (Fin.tail a))).restrictScalars C := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  induction i using Fin.cases with
  | zero => exact (IntermediateField.mem_restrictScalars C).2 (mem_adjoin_of_mem_base C₁ _ h0)
  | succ j =>
    exact (IntermediateField.mem_restrictScalars C).2
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

def inclusionOfMem {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (K : IntermediateField C M) (E : IntermediateField C₁ M) (h : ∀ x ∈ K, x ∈ E) :
    letI := normedAlgebraOfIntermediateFieldTower C₁ E; K →ₐ[C] E :=
  letI := normedAlgebraOfIntermediateFieldTower C₁ E
  { toFun := fun x => ⟨x, h x x.2⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext rfl
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl
    commutes' := fun c => Subtype.ext (by
      rw [IsScalarTower.algebraMap_apply C C₁ E]
      rfl) }

theorem isConnectedTensorSpectrum_of_subset_tower (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (C₁ : IntermediateField C M) (K : IntermediateField C M) (E : IntermediateField C₁ M)
    (h : ∀ x ∈ K, x ∈ E) (hE : letI := normedAlgebraOfIntermediateFieldTower C₁ E; IsConnectedTensorSpectrum C E) : IsConnectedTensorSpectrum C K := by
  letI := normedAlgebraOfIntermediateFieldTower C₁ E
  exact isConnected_tensorSpectrum_of_isometry hAm (inclusionOfMem C₁ K E h) (fun _ => rfl) hE

theorem isConnectedTensorSpectrum_relativeAlgebraicClosure_range_succ {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) {C : Type u} [NormedField C]
    [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) {m : ℕ} (a : Fin (m + 1) → M)
    (h1 : IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M {a 0}))
    (ih : IsCompleteAlgClosedBase p (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) →
      IsConnectedTensorSpectrum (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) (relativeAlgebraicClosure (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) M (Set.range (Fin.tail a)))) :
    IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M (Set.range a)) := by
  have hB₁ : IsCompleteAlgClosedBase p (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) := isCompleteAlgClosedBase_intermediateFieldClosure hCl hC _ (isAlgClosed_relativeAlgebraicClosure _)
  have h0 : IsConnectedTensorSpectrum C (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) := isConnectedTensorSpectrum_intermediateFieldClosure hAm _ h1
  have ha0 : a 0 ∈ intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0}) := le_intermediateFieldClosure _ (mem_relativeAlgebraicClosure_singleton_self (a 0))
  have memE : ∀ x ∈ relativeAlgebraicClosure C M (Set.range a),
      x ∈ relativeAlgebraicClosure (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) M (Set.range (Fin.tail a)) := fun x hx =>
    mem_relativeAlgebraicClosure_of_adjoin_le (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) (Set.range a) (Set.range (Fin.tail a))
      (adjoin_range_le_adjoin_tail_restrictScalars (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) a ha0) hx
  refine isConnectedTensorSpectrum_of_subset_tower hAm (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) (relativeAlgebraicClosure C M (Set.range a)) _ memE ?_
  letI := normedAlgebraOfIntermediateFieldTower (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) (relativeAlgebraicClosure (intermediateFieldClosure C (relativeAlgebraicClosure C M {a 0})) M (Set.range (Fin.tail a)))
  exact isConnectedTensorSpectrum_trans h0 (ih hB₁)

theorem isConnectedTensorSpectrum_relativeAlgebraicClosure_range {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u})
    (Cond : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], Prop)
    (hered : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M),
      Cond C → Cond C₁)
    (one : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], IsCompleteAlgClosedBase p C → Cond C →
      ∀ a : M, IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M {a})) (m : ℕ) :
    ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], IsCompleteAlgClosedBase p C → Cond C →
      ∀ a : Fin m → M, IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M (Set.range a)) := by
  induction m with
  | zero =>
    intro C _ _ hC hc a
    refine isConnectedTensorSpectrum_of_le hAm (relativeAlgebraicClosure_mono ?_) (one C hC hc 0)
    rw [Set.range_eq_empty]
    exact IntermediateField.adjoin.mono _ _ _ (Set.empty_subset _)
  | succ m ih =>
    intro C _ _ hC hc a
    exact isConnectedTensorSpectrum_relativeAlgebraicClosure_range_succ hAm hCl hC a (one C hC hc (a 0))
      (fun hB => ih _ hB (hered C _ hc) (Fin.tail a))

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
