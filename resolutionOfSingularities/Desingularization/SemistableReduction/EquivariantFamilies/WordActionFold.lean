import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantWordProduct
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem norm_add_le_one {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

section
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
  (ℓ : Fin e → HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)

theorem foldr_act_mem_pointsOver (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : l.foldr (fun i Q => (ℓ i).act Q ![s i]) P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := by
  induction l with
  | nil => exact hP
  | cons j l ih =>
    exact act_mem_pointsOver (ℓ j) ih fun i => by fin_cases i; exact hs j

theorem foldr_act_apply_eq_of_forall_act_apply (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    l.foldr (fun i Q => (ℓ i).act Q ![s i]) P f = P f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [hf j _ (foldr_act_mem_pointsOver ℓ s hs l hP) _ (fun i => by fin_cases i; exact hs j), ih]

theorem foldl_act_apply_eq_of_forall_act_apply (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    l.foldl (fun Q i => (ℓ i).act Q ![s i]) P f = P f := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have h1 : ∀ i, ‖(![s j] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i‖ ≤ 1 := fun i => by fin_cases i; exact hs j
    rw [ih (act_mem_pointsOver (ℓ j) hP h1), hf j _ hP _ h1]

end

theorem mkPointClassOver_congr {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (h : P = Q) : Desingularization.AbsorbingWords.mkPointClassOver P hP = Desingularization.AbsorbingWords.mkPointClassOver Q hQ := by subst h; rfl

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
