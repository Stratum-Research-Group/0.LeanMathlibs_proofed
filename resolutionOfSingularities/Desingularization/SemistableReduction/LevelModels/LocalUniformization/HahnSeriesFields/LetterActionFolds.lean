import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EquivariantWordEvaluation
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem norm_add_le_one {x y : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

section
variable [CompleteSpace (RealHahnSeriesField κ)] [IsAlgClosed (RealHahnSeriesField κ)] {e : ℕ}
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) 1)

theorem foldr_act_mem_pointsOverValuation (s : Fin e → RealHahnSeriesField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (l : List (Fin e)) {P : K →ₐ[k] RealHahnSeriesField κ}
    (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) : l.foldr (fun i Q => (ℓ i).act Q ![s i]) P ∈ pointsOverValuation k κ (normAbsoluteValue K) := by
  induction l with
  | nil => exact hP
  | cons j l ih =>
    exact letter_act_mem_pointsOverValuation (ℓ j) ih fun i => by fin_cases i; exact hs j

theorem apply_foldr_act_eq_of_act_apply_eq (s : Fin e → RealHahnSeriesField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ pointsOverValuation k κ (normAbsoluteValue K), ∀ s' : Fin 1 → RealHahnSeriesField κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) :
    l.foldr (fun i Q => (ℓ i).act Q ![s i]) P f = P f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [hf j _ (foldr_act_mem_pointsOverValuation ℓ s hs l hP) _ (fun i => by fin_cases i; exact hs j), ih]

theorem apply_foldl_act_eq_of_act_apply_eq (s : Fin e → RealHahnSeriesField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ pointsOverValuation k κ (normAbsoluteValue K), ∀ s' : Fin 1 → RealHahnSeriesField κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) :
    l.foldl (fun Q i => (ℓ i).act Q ![s i]) P f = P f := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have h1 : ∀ i, ‖(![s j] : Fin 1 → RealHahnSeriesField κ) i‖ ≤ 1 := fun i => by fin_cases i; exact hs j
    rw [ih (letter_act_mem_pointsOverValuation (ℓ j) hP h1), hf j _ hP _ h1]

end

theorem pointClass_congr {P Q : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K))
    (h : P = Q) : pointClass P hP = pointClass Q hQ := by subst h; rfl

section
variable [CompleteSpace (RealHahnSeriesField κ)] [IsAlgClosed (RealHahnSeriesField κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClass k κ (normAbsoluteValue K), MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClass k κ (normAbsoluteValue K), (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : IsEquivariantExtension S R sh u h)
  {e : ℕ} (α : Fin e → Fin (M * N) → k₀)
  (hα : ∀ y₀ j, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α j i)) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClass k κ (normAbsoluteValue K) → PointClass k κ (normAbsoluteValue K))
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
    ((wordEval (h y₀) (fun _ => 1) (fun j i => algebraMap k₀ κ (α j i)) s).1 y).1)
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) 1)
  (hstep : ∀ j P hP (s : RealHahnSeriesField κ), ‖s‖ ≤ 1 → ∃ hQ,
    ((h (pointClass P hP) (fun i => algebraMap k₀ κ (α j i)) (s.coeff 0)).1 ⟨pointClass P hP, rfl⟩).1 =
      pointClass ((ℓ j).act P ![s]) hQ)
include hExt hα hΘ hstep

theorem pointClass_foldr_letter_act {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) (s : Fin e → RealHahnSeriesField κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    pointClass ((List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P) (foldr_act_mem_pointsOverValuation ℓ s hs _ hP) =
      Θb (fun i => (s i).coeff 0) (pointClass P hP) := by
  let X := {Q : K →ₐ[k] RealHahnSeriesField κ // Q ∈ pointsOverValuation k κ (normAbsoluteValue K)}
  let act : Fin e → X → X := fun j x =>
    ⟨(ℓ j).act x.1 ![s j], letter_act_mem_pointsOverValuation (ℓ j) x.2 fun i => by fin_cases i; exact hs j⟩
  have hfold : ∀ (l : List (Fin e)) (x : X),
      (l.foldr act x).1 = l.foldr (fun i Q => (ℓ i).act Q ![s i]) x.1 := by
    intro l x
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons, act, ih]
  have key := foldr_finRange_eq_wordEval hExt (fun j i => algebraMap k₀ κ (α j i)) hα Θb hΘ (fun i => (s i).coeff 0)
    (fun x : X => pointClass x.1 x.2) act (fun j x => by
      obtain ⟨hQ, heq⟩ := hstep j x.1 x.2 (s j) (hs j)
      exact heq.symm) ⟨P, hP⟩
  rw [← key]
  exact pointClass_congr _ _ (hfold (List.finRange e) ⟨P, hP⟩).symm

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
