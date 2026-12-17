import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EvaluationAwayLift
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding evalAt evalAt_C evalAt_X evalAt_apply awayLift awayLift_algebraMap awayLift_mul_pow awayLift_unique norm_evalAt_sub_le norm_awayLift
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {N : ℕ}

noncomputable def evalAt (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) : MvPolynomial (Fin N) K →+* OfResidueField κ :=
  eval₂Hom (Q : K →+* OfResidueField κ) c

theorem evalAt_apply (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p = eval₂ (Q : K →+* OfResidueField κ) c p := rfl

theorem evalAt_C (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (a : K) : evalAt Q c (C a) = Q a := by
  rw [evalAt_apply, eval₂_C]; rfl

theorem evalAt_X (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (i : Fin N) : evalAt Q c (X i) = c i := by
  rw [evalAt_apply, eval₂_X]

theorem norm_evalAt_sub_le {Q₀ Q₁ Q₂ : K →ₐ[k] OfResidueField κ} {c₀ c₁ c₂ : Fin N → OfResidueField κ}
    (h₀ : IsGaussPoint Q₀ c₀) (hQ₀ : ∀ f, ‖Q₀ f‖ = v f) (hQ₁ : ∀ f, ‖Q₁ f‖ = v f)
    (hc₁ : ∀ i, ‖c₁ i‖ ≤ 1) (hc₂ : ∀ i, ‖c₂ i‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ)
    (p : MvPolynomial (Fin N) K) : ‖evalAt Q₁ c₁ p - evalAt Q₂ c₂ p‖ ≤ θ * ‖evalAt Q₀ c₀ p‖ := by
  rw [evalAt_apply, evalAt_apply, evalAt_apply, eval₂_eq_sum, eval₂_eq_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hθ (norm_nonneg _)) fun m _ => ?_
  have hv : v (p.coeff m) ≤ ‖eval₂ (Q₀ : K →+* OfResidueField κ) c₀ p‖ := (hQ₀ _).symm.trans_le (h₀.2 p m)
  have hM : ‖∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i‖ ≤ θ :=
    norm_prod_sub_prod_le _ hθ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₁ i))
      (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₂ i))
      (fun i => norm_pow_sub_pow_le hθ (hc₁ i) (hc₂ i) (hc i) _)
  have hM2 : ‖∏ i, c₂ i ^ m i‖ ≤ 1 := norm_prod_pow_le_one hc₂ m
  have e : Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i =
      Q₁ (p.coeff m) * (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i) +
        (Q₁ (p.coeff m) - Q₂ (p.coeff m)) * ∏ i, c₂ i ^ m i := by ring
  change ‖Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i‖ ≤ _
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · rw [hQ₁]
    nlinarith [norm_nonneg (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i), (v.nonneg (p.coeff m))]
  · have := hQ (p.coeff m)
    nlinarith [norm_nonneg (Q₁ (p.coeff m) - Q₂ (p.coeff m)), norm_nonneg (∏ i, c₂ i ^ m i),
      v.nonneg (p.coeff m)]

variable (U : MvPolynomial (Fin N) K)

noncomputable def localizationLift (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (h : evalAt Q c U ≠ 0) :
    Localization.Away U →+* OfResidueField κ :=
  IsLocalization.Away.lift U (g := evalAt Q c) (isUnit_iff_ne_zero.2 h)

theorem localizationLift_algebraMap (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (h : evalAt Q c U ≠ 0)
    (p : MvPolynomial (Fin N) K) :
    localizationLift U Q c h (algebraMap _ (Localization.Away U) p) = evalAt Q c p :=
  IsLocalization.Away.lift_eq _ _ _

theorem localizationLift_mul_pow (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (h : evalAt Q c U ≠ 0)
    {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    localizationLift U Q c h r * evalAt Q c U ^ n = evalAt Q c p := by
  have h1 := congrArg (localizationLift U Q c h) e
  rwa [map_mul, localizationLift_algebraMap, localizationLift_algebraMap, map_pow] at h1

theorem norm_localizationLift {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ} {h : evalAt Q c U ≠ 0}
    (hU : ‖evalAt Q c U‖ = 1) {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    ‖localizationLift U Q c h r‖ = ‖evalAt Q c p‖ := by
  have h1 := congrArg norm (localizationLift_mul_pow U Q c h e)
  rwa [norm_mul, norm_pow, hU, one_pow, mul_one] at h1

theorem localizationLift_unique {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ} {h : evalAt Q c U ≠ 0}
    {φ : Localization.Away U → OfResidueField κ}
    (hφ : ∀ (r : Localization.Away U) (p : MvPolynomial (Fin N) K) (n : ℕ),
      r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p →
        φ r * evalAt Q c U ^ n = evalAt Q c p) (r : Localization.Away U) : φ r = localizationLift U Q c h r := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := hφ r p n e
  rw [← localizationLift_mul_pow U Q c h e] at h1
  exact mul_right_cancel₀ (pow_ne_zero n h) h1

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
