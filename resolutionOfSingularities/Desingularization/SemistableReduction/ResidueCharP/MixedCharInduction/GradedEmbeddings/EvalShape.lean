import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EvalShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWord
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MapCoeffsPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWordSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.StabilizerFlatRank
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass residueFieldImage pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData paramsOfConst evalShape_cons evalShape_injective_of_isLegalShape smul_evalShape isLegalShape_of_cons applyShapeLetter_inl applyShapeLetter_inr
universe uk

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_zero_iff
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
section
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem smul_evalShape (g : isometries k (OfResidueField κ)) : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : PointClass k κ v), S.IsLegalShape R l α s y →
    g • S.evalShape R l α s y = S.evalShape R l (fun i j => S.res g (α i j)) (S.res g s) (g • y)
  | [], _, _, _, _ => rfl
  | x :: l, α, s, y, h => by
    rw [evalShape_cons, evalShape_cons, smul_evalShape g l α s _ (isLegalShape_of_isLegalShape_cons R h)]
    congr 1
    rcases x with ⟨l', j⟩ | b
    · rw [letterStep_inl, letterStep_inl]
      exact S.mv_smul g l' (α j) y (h [] l l' j rfl)
    · rw [letterStep_inr, letterStep_inr, R.rho_smul]
      cases b <;> simp [map_neg]

theorem evalShape_injective : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (α : Fin M → Fin N → κ) (s : κ)
    (y y' : PointClass k κ v), S.IsLegalShape R l α s y → S.IsLegalShape R l α s y' →
    S.evalShape R l α s y = S.evalShape R l α s y' → y = y'
  | [], _, _, _, _, _, _, e => e
  | x :: l, α, s, y, y', h, h', e => by
    rw [evalShape_cons, evalShape_cons] at e
    have e' := evalShape_injective l α s _ _ (isLegalShape_of_isLegalShape_cons R h) (isLegalShape_of_isLegalShape_cons R h') e
    rcases x with ⟨l', j⟩ | b
    · rw [letterStep_inl, letterStep_inl] at e'
      exact S.eq_of_move_eq l' (h [] l l' j rfl) (h' [] l l' j rfl) e'
    · rw [letterStep_inr, letterStep_inr] at e'
      have := congrArg (R.rho (-(if b then s else -s))) e'
      rwa [← R.rho_add, ← R.rho_add, neg_add_cancel, R.rho_zero, R.rho_zero] at this

end

section
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass residueFieldImage pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData paramsOfConst evalShape_cons evalShape_injective_of_isLegalShape smul_evalShape isLegalShape_of_cons applyShapeLetter_inl applyShapeLetter_inr
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding classMap classMap_basePoint_eq_evalShape classMap_eq_evalShape_of_isGeneric aeval_blockParams_reducedDenominator_ne_zero pointClass_congr
theorem aeval_constants_reducedDenominator_ne_zero : aeval St.α₀ (St.reducedDenominator hc (toPointClass St.B.P₀ St.hP₀)) ≠ 0 := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc _ St.hP₀ rfl St.α₀ St.t₀, ← St.hc₀]
  intro h0
  have := (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff (le_of_eq St.B.adm.norm_U)).1 h0
  rw [St.B.adm.norm_U] at this
  exact lt_irrefl _ this

theorem classMap_basePoint_eq_evalShape : St.classMap hc St.α₀ St.t₀ (toPointClass St.B.P₀ St.hP₀) =
    S.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀ (toPointClass St.B.P₀ St.hP₀) := by
  have ha : IsAdmissible v St.denominator St.B.P₀ (constParams St.α₀ St.t₀) := St.hc₀ ▸ St.B.adm
  rw [St.classMap_eq_toPointClass_of_near hc (St.aeval_constants_reducedDenominator_ne_zero hc) St.hP₀ rfl ha le_rfl zero_lt_one (fun i => by simp), ← St.hev]
  refine toPointClass_congr ?_ _ _
  rw [St.B.transportedPoint_congr rfl St.hc₀.symm ha St.B.adm, St.B.transportedPoint_basePoint]

include hsh in
theorem classMap_eq_evalShape_of_isGeneric [IsAlgClosed κ] (z : PointClass k κ v) (α : Fin (M * N) → κ) (s : κ)
    (hg : IsGeneric k₀ (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α s)) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  set y₀ := toPointClass St.B.P₀ St.hP₀
  have hL₀ : (S.L (S.xi y₀) : Set κ) = residueImage St.B.P₀ := hc.2.1 _ _
  have hB₀ : (algebraicMatroid k₀ κ).IsRkFinite (S.L (S.xi y₀)) := S.L_fin _
  have hBz : (algebraicMatroid k₀ κ).IsRkFinite (S.L (S.xi z)) := S.L_fin _
  obtain ⟨g₁, hg₁⟩ := S.trans y₀ z
  have h1 : IsGeneric k₀ (S.L (S.xi z)) fun j => S.res g₁ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) := by
    have := (hL₀ ▸ St.gen).image hB₀ (S.res g₁)
    rwa [← S.residueField_grade_smul, hg₁] at this
  obtain ⟨τ, hτfix, hτ⟩ := IsGeneric.exists_algEquiv_fixing_closure_map_eq hBz h1 hg
  obtain ⟨g₂, hg₂z, hg₂⟩ := S.lift z τ fun c hc' => hτfix c
    (Matroid.subset_closure (algebraicMatroid k₀ κ) _ (by rw [algebraicMatroid_ground_eq_univ]; exact subset_univ _) hc')
  set g := g₂ * g₁
  have hgz : g • y₀ = z := by rw [mul_smul, hg₁, hg₂z]
  have hgx : ∀ j, S.res g (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) =
      Fin.snoc (α := fun _ => κ) α s j := fun j => by
    rw [map_mul, AlgEquiv.mul_apply, hg₂, hτ j]
  have hα : (fun i => S.res g (St.α₀ i)) = α := funext fun i => by
    have := hgx (Fin.castSucc i); simpa using this
  have hs : S.res g St.t₀ = s := by
    have := hgx (Fin.last _); simpa using this
  have hgen0 : IsGenericBlock k₀ (S.L (S.xi y₀)) fun i j => St.α₀ (finProdFinEquiv (i, j)) := by
    have := (hL₀ ▸ St.gen).comp (fun x : Fin M × Fin N => Fin.castSucc (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ fun x : Fin M × Fin N =>
        Fin.castSucc (finProdFinEquiv (x.1, x.2))) = fun x => St.α₀ (finProdFinEquiv (x.1, x.2)) := by
      funext x; simp
    rw [e] at this
    exact this
  obtain ⟨hall, -⟩ := hsh y₀ _ hgen0
  rw [← hgz, ← hα, ← hs, St.classMap_smul hc g y₀ St.α₀ St.t₀ (St.aeval_constants_reducedDenominator_ne_zero hc), St.classMap_basePoint_eq_evalShape hc,
    smul_evalShape R g sh _ _ _ (hall St.t₀).1]

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
