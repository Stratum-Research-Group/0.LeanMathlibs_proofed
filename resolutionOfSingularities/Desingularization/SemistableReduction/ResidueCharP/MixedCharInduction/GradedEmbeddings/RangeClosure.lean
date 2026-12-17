import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding admissibleSubalgebra evalAt evalAt_C evalAt_mem_rangeClosure awayLift awayLift_mul_pow mem_rangeClosure_of_mul_pow_eq mem_range_awayLift_iff norm_eq_one_of_le_one_of_coeff_zero_ne_zero
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_mul norm_sub_lt_one_of_coeff_zero_eq
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {N : ℕ} (P₀ : K →ₐ[k] OfResidueField κ) (c₀ : Fin N → OfResidueField κ)

theorem mem_range_localizationLift_iff {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : OfResidueField κ} :
    x ∈ range (localizationLift U P₀ c₀ h) ↔ ∃ p n, x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
    exact ⟨p, n, localizationLift_mul_pow U P₀ c₀ h e⟩
  · rintro ⟨p, n, e⟩
    let r := IsLocalization.mk' (Localization.Away U) p (⟨U ^ n, n, rfl⟩ : Submonoid.powers U)
    have e2 := localizationLift_mul_pow U P₀ c₀ h (IsLocalization.mk'_spec (Localization.Away U) p
      (⟨U ^ n, n, rfl⟩ : Submonoid.powers U))
    exact ⟨r, mul_right_cancel₀ (pow_ne_zero n h) (e2.trans e.symm)⟩

theorem mem_rangeClosure_of_mul_pow_eq_evalAt {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : OfResidueField κ} (p : MvPolynomial (Fin N) K)
    (n : ℕ) (e : x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p) : x ∈ rangeClosure (localizationLift U P₀ c₀ h) := by
  obtain ⟨r, rfl⟩ := (mem_range_localizationLift_iff P₀ c₀ h).2 ⟨p, n, e⟩
  exact mem_rangeClosure _ r

theorem evalAt_mem_rangeClosure {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) (p : MvPolynomial (Fin N) K) :
    evalAt P₀ c₀ p ∈ rangeClosure (localizationLift U P₀ c₀ h) :=
  mem_rangeClosure_of_mul_pow_eq_evalAt P₀ c₀ h p 0 (by rw [pow_zero, mul_one])

noncomputable def closureSubalgebra {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) : Subalgebra k (OfResidueField κ) :=
  { (rangeClosure (localizationLift U P₀ c₀ h)).toSubsemiring with
    algebraMap_mem' := fun a => by
      have := evalAt_mem_rangeClosure P₀ c₀ h (C (algebraMap k K a))
      rwa [evalAt_C, AlgHom.commutes] at this }

theorem norm_eq_one_of_coeff_zero_ne_zero {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hx0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 := by
  refine hx.antisymm ?_
  have := TeichmullerSeries.exp_neg_le_norm_of_coeff_ne_zero hx0
  rwa [neg_zero, Real.exp_zero] at this

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
