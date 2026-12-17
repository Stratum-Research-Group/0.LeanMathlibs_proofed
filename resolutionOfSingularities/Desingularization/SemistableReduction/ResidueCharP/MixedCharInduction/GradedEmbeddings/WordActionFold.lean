import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterActionFolds
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ComposableMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointsOver
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding pointClass_foldr_letter_act apply_foldl_act_eq_of_act_apply_eq apply_foldr_act_eq_of_act_apply_eq norm_add_le_one normAbsoluteValue pointClass_congr letter_act_mem_pointsOverValuation foldr_act_mem_pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem norm_add_le_one {x y : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

section
variable [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {e : ℕ}
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1)

theorem foldr_act_mem_pointsOver (s : Fin e → OfResidueField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (l : List (Fin e)) {P : K →ₐ[k] OfResidueField κ}
    (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) : l.foldr (fun i Q => (ℓ i).act Q ![s i]) P ∈ pointsOver k κ (normAbsoluteValue K) := by
  induction l with
  | nil => exact hP
  | cons j l ih =>
    exact act_mem_pointsOver (ℓ j) ih fun i => by fin_cases i; exact hs j

theorem foldr_act_apply_eq_of_act_apply_eq (s : Fin e → OfResidueField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → OfResidueField κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) :
    l.foldr (fun i Q => (ℓ i).act Q ![s i]) P f = P f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [hf j _ (foldr_act_mem_pointsOver ℓ s hs l hP) _ (fun i => by fin_cases i; exact hs j), ih]

theorem foldl_act_apply_eq_of_act_apply_eq (s : Fin e → OfResidueField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → OfResidueField κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) :
    l.foldl (fun Q i => (ℓ i).act Q ![s i]) P f = P f := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have h1 : ∀ i, ‖(![s j] : Fin 1 → OfResidueField κ) i‖ ≤ 1 := fun i => by fin_cases i; exact hs j
    rw [ih (act_mem_pointsOver (ℓ j) hP h1), hf j _ hP _ h1]

end

theorem toPointClass_congr {P Q : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K))
    (h : P = Q) : toPointClass P hP = toPointClass Q hQ := by subst h; rfl

section
variable [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClass k κ (normAbsoluteValue K), MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClass k κ (normAbsoluteValue K), (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : IsEquivariantExtension S R sh u h)
  {e : ℕ} (α : Fin e → Fin (M * N) → k₀)
  (hα : ∀ y₀ j, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α j i)) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClass k κ (normAbsoluteValue K) → PointClass k κ (normAbsoluteValue K))
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
    ((wordEval (h y₀) (fun _ => 1) (fun j i => algebraMap k₀ κ (α j i)) s).1 y).1)
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1)
  (hstep : ∀ j P hP (s : OfResidueField κ), ‖s‖ ≤ 1 → ∃ hQ,
    ((h (toPointClass P hP) (fun i => algebraMap k₀ κ (α j i)) (s.coeff 0)).1 ⟨toPointClass P hP, rfl⟩).1 =
      toPointClass ((ℓ j).act P ![s]) hQ)
include hExt hα hΘ hstep

theorem toPointClass_foldr_act {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (s : Fin e → OfResidueField κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    toPointClass ((List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P) (foldr_act_mem_pointsOver ℓ s hs _ hP) =
      Θb (fun i => (s i).coeff 0) (toPointClass P hP) := by
  let X := {Q : K →ₐ[k] OfResidueField κ // Q ∈ pointsOver k κ (normAbsoluteValue K)}
  let act : Fin e → X → X := fun j x =>
    ⟨(ℓ j).act x.1 ![s j], act_mem_pointsOver (ℓ j) x.2 fun i => by fin_cases i; exact hs j⟩
  have hfold : ∀ (l : List (Fin e)) (x : X),
      (l.foldr act x).1 = l.foldr (fun i Q => (ℓ i).act Q ![s i]) x.1 := by
    intro l x
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons, act, ih]
  have key := foldr_finRange_eq_wordEval hExt (fun j i => algebraMap k₀ κ (α j i)) hα Θb hΘ (fun i => (s i).coeff 0)
    (fun x : X => toPointClass x.1 x.2) act (fun j x => by
      obtain ⟨hQ, hE⟩ := hstep j x.1 x.2 (s j) (hs j)
      exact hE.symm) ⟨P, hP⟩
  rw [← key]
  exact toPointClass_congr _ _ (hfold (List.finRange e) ⟨P, hP⟩).symm

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
