import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormedSubalgebraClosure
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
attribute [local instance] normedSubalgebra
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_algClosureIn_self {C : Type u} [NormedField C] [NormedAlgebra C M] (a : M) : a ∈ analyticRing C M {a} := by
  rw [mem_algClosureIn]
  exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C {a}) (A := M)
    ⟨a, IntermediateField.mem_adjoin_simple_self C a⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem algClosureIn_mono {C : Type u} [NormedField C] [NormedAlgebra C M] {S T : Set M}
    (h : IntermediateField.adjoin C S ≤ IntermediateField.adjoin C T) : analyticRing C M S ≤ analyticRing C M T := by
  intro x hx
  rw [mem_algClosureIn, isAlgebraic_toSubfield] at hx ⊢
  exact isAlgebraic_subfield_mono (fun y hy => h hy) hx

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_adjoin_of_subset {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (T : Set M) {y : M} (hy : y ∈ C₁) :
    y ∈ IntermediateField.adjoin C₁ T :=
  (IntermediateField.adjoin C₁ T).algebraMap_mem ⟨y, hy⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_algClosureIn_of_mem {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (S T : Set M) (hST : IntermediateField.adjoin C S ≤
      (IntermediateField.adjoin C₁ T).restrictScalars C) {x : M} (hx : x ∈ analyticRing C M S) :
    x ∈ analyticRing C₁ M T := by
  rw [mem_algClosureIn, isAlgebraic_toSubfield] at hx ⊢
  exact isAlgebraic_subfield_mono (fun y hy => hST hy) hx

omit [CompleteSpace M] [IsAlgClosed M] in
theorem adjoin_le_of_subset {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    {m : ℕ} (a : Fin (m + 1) → M) (h0 : a 0 ∈ C₁) :
    IntermediateField.adjoin C (Set.range a) ≤
      (IntermediateField.adjoin C₁ (Set.range (Fin.tail a))).restrictScalars C := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  induction i using Fin.cases with
  | zero => exact (IntermediateField.mem_restrictScalars C).2 (mem_adjoin_of_subset C₁ _ h0)
  | succ j =>
    exact (IntermediateField.mem_restrictScalars C).2
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

def subalgebraInclusion {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (K : IntermediateField C M) (E : IntermediateField C₁ M) (h : ∀ x ∈ K, x ∈ E) :
    letI := normedSubalgebraClosure C₁ E; K →ₐ[C] E :=
  letI := normedSubalgebraClosure C₁ E
  { toFun := fun x => ⟨x, h x x.2⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext rfl
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl
    commutes' := fun c => Subtype.ext (by
      rw [IsScalarTower.algebraMap_apply C C₁ E]
      rfl) }

theorem le_of_inclusion (hAm : amalgamation.{u}) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (C₁ : IntermediateField C M) (K : IntermediateField C M) (E : IntermediateField C₁ M)
    (h : ∀ x ∈ K, x ∈ E) (hE : letI := normedSubalgebraClosure C₁ E; IsConnectedAt C E) : IsConnectedAt C K := by
  letI := normedSubalgebraClosure C₁ E
  exact isConnectedAt_of_le hAm (subalgebraInclusion C₁ K E h) (fun _ => rfl) hE

theorem isConnected_tower_succ {p : ℕ} (hAm : amalgamation.{u}) (hCl : algebraicClosure.{u}) {C : Type u} [NormedField C]
    [NormedAlgebra C M] (hC : BaseData p C) {m : ℕ} (a : Fin (m + 1) → M)
    (h1 : IsConnectedAt C (analyticRing C M {a 0}))
    (ih : BaseData p (closure C (analyticRing C M {a 0})) →
      IsConnectedAt (closure C (analyticRing C M {a 0})) (analyticRing (closure C (analyticRing C M {a 0})) M (Set.range (Fin.tail a)))) :
    IsConnectedAt C (analyticRing C M (Set.range a)) := by
  have hB₁ : BaseData p (closure C (analyticRing C M {a 0})) := baseChange_closure hCl hC _ (isAlgClosed_algClosureIn _)
  have h0 : IsConnectedAt C (closure C (analyticRing C M {a 0})) := isConnectedAt_closure hAm _ h1
  have ha0 : a 0 ∈ closure C (analyticRing C M {a 0}) := le_closure _ (mem_algClosureIn_self (a 0))
  have memE : ∀ x ∈ analyticRing C M (Set.range a),
      x ∈ analyticRing (closure C (analyticRing C M {a 0})) M (Set.range (Fin.tail a)) := fun x hx =>
    mem_algClosureIn_of_mem (closure C (analyticRing C M {a 0})) (Set.range a) (Set.range (Fin.tail a))
      (adjoin_le_of_subset (closure C (analyticRing C M {a 0})) a ha0) hx
  refine le_of_inclusion hAm (closure C (analyticRing C M {a 0})) (analyticRing C M (Set.range a)) _ memE ?_
  letI := normedSubalgebraClosure (closure C (analyticRing C M {a 0})) (analyticRing (closure C (analyticRing C M {a 0})) M (Set.range (Fin.tail a)))
  exact isConnectedAt_trans h0 (ih hB₁)

theorem isConnected_tower {p : ℕ} (hAm : amalgamation.{u}) (hCl : algebraicClosure.{u})
    (Cond : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], Prop)
    (hered : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M),
      Cond C → Cond C₁)
    (one : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], BaseData p C → Cond C →
      ∀ a : M, IsConnectedAt C (analyticRing C M {a})) (m : ℕ) :
    ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], BaseData p C → Cond C →
      ∀ a : Fin m → M, IsConnectedAt C (analyticRing C M (Set.range a)) := by
  induction m with
  | zero =>
    intro C _ _ hC hc a
    refine isConnectedAt_mono hAm (algClosureIn_mono ?_) (one C hC hc 0)
    rw [Set.range_eq_empty]
    exact IntermediateField.adjoin.mono _ _ _ (Set.empty_subset _)
  | succ m ih =>
    intro C _ _ hC hc a
    exact isConnected_tower_succ hAm hCl hC a (one C hC hc (a 0))
      (fun hB => ih _ hB (hered C _ hc) (Fin.tail a))

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
