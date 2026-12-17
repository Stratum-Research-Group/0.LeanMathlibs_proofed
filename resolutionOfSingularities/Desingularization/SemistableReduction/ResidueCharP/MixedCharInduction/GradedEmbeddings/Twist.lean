import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TwistedCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_C_of_ne RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_eq_zero_of_lt_order RealHahnSeriesField.coeff_order_ne_zero RealHahnSeriesField.coeff_sub RealHahnSeriesField.ext RealHahnSeriesField.mk RealHahnSeriesField.norm_C_le_one RealHahnSeriesField.norm_le_norm_of_support_subset RealHahnSeriesField.norm_lt_exp_iff RealHahnSeriesField.norm_of_ne_zero RealHahnSeriesField.order_mul hahnField_isAlgClosed hahnField_sphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding integerSubring coeff_zero_eq_of_norm_sub_lt_one coeff_zero_mul exists_mem_gradedTrivial_smul_toNearQuotient_eq leadingCoeffHom coeff_order_mul norm_sub_lt_one_of_coeff_zero_eq order_eq_of_norm_eq twistCoeff twistCoeff_coeff twistCoeff_mul
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]

def twist (c : ℝ → κ) (x : OfResidueField κ) : OfResidueField κ :=
  TeichmullerSeries.mkOfResidueField (fun γ => c γ * x.coeff γ) (x.isWF_support.mono fun γ hγ e => hγ (by simp [e]))

theorem coeff_twist (c : ℝ → κ) (x : OfResidueField κ) (γ : ℝ) : (twist c x).coeff γ = c γ * x.coeff γ := rfl

noncomputable def twistCharacter {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0) : Multiplicative ℝ →* κˣ :=
  MonoidHom.mk' (fun g => Units.mk0 (c g.toAdd) (h _)) fun a b => Units.ext (hc a.toAdd b.toAdd)

theorem twist_eq_twistByCharacter {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0) (he : c (TeichmullerSeries.Parameters.e κ) = 1) (x : OfResidueField κ) :
    twist c x = TeichmullerSeries.twistRingHom (twistCharacter hc h) (Units.ext he) x := TeichmullerSeries.ext fun _ => mul_comm _ _

theorem twist_mul {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0) (he : c (TeichmullerSeries.Parameters.e κ) = 1)
    (x y : OfResidueField κ) : twist c (x * y) = twist c x * twist c y := by
  rw [twist_eq_twistByCharacter hc h he, twist_eq_twistByCharacter hc h he, twist_eq_twistByCharacter hc h he, map_mul]

theorem twist_add {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0) (he : c (TeichmullerSeries.Parameters.e κ) = 1)
    (x y : OfResidueField κ) : twist c (x + y) = twist c x + twist c y := by
  rw [twist_eq_twistByCharacter hc h he, twist_eq_twistByCharacter hc h he, twist_eq_twistByCharacter hc h he, map_add]

theorem ord_eq_of_norm_eq {x y : OfResidueField κ} (hx : x ≠ 0) (h : ‖y‖ = ‖x‖) : y.order = x.order := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h.symm)
  rw [TeichmullerSeries.norm_eq_exp_neg_order hx, TeichmullerSeries.norm_eq_exp_neg_order hy] at h
  exact neg_injective (Real.exp_injective h)

theorem coeff_ord_mul {x y : OfResidueField κ} (_hx : x ≠ 0) (_hy : y ≠ 0) :
    (x * y).coeff (x * y).order = x.coeff x.order * y.coeff y.order := by
  exact TeichmullerSeries.leadingCoeff_mul x y

noncomputable def leadingCoeffHom (Q : K →ₐ[k] OfResidueField κ) : Kˣ →* κˣ :=
  MonoidHom.mk' (fun f => Units.mk0 ((Q f).coeff (Q f).order) (TeichmullerSeries.coeff_order_ne_zero (by simp)))
    fun f g => Units.ext (by
      simp only [Units.val_mul, map_mul, Units.val_mk0]
      exact coeff_ord_mul (by simp) (by simp))

theorem exists_gradedTrivial_smul_toNearQuotient_eq [IsAlgClosed κ] {P Q : K →ₐ[k] OfResidueField κ} (h : HasSameLeadingTerms P Q) :
    ∃ g : isometries k (OfResidueField κ), (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ) ∧ g • toNearQuotient P = toNearQuotient Q := by
  have : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  obtain ⟨g, h1, h2⟩ := exists_gradedTrivial_smul_basePoint_eq (ofResidueFieldSphericallyComplete κ) (P := P) ⟨toNearQuotient Q, toNearQuotient_mem_gradedClasses_iff.2 h⟩
  exact ⟨g, h1, congrArg Subtype.val h2⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
