import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_sub RealHahnSeriesField.mk RealHahnSeriesField.norm_C RealHahnSeriesField.norm_C_le_one RealHahnSeriesField.norm_le_one_iff RealHahnSeriesField.norm_lt_one_iff hahnField_sphericallyComplete residueFieldImage
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding integerSubring coeff_zero_eq_of_norm_sub_lt_one coeff_zero_eq_zero_iff coeff_zero_mul coeff_zero_one norm_sub_C_coeff_zero_lt_one norm_sub_lt_one_of_coeff_zero_eq residueMap
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k κ]

theorem coeff_zero_eq_of_norm_sub_lt_one {x y : OfResidueField κ} (h : ‖x - y‖ < 1) : x.coeff 0 = y.coeff 0 := by
  exact TeichmullerSeries.norm_sub_lt_one_iff.1 h 0 le_rfl

theorem norm_sub_lt_one_of_coeff_zero_eq {x y : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x.coeff 0 = y.coeff 0) :
    ‖x - y‖ < 1 := TeichmullerSeries.norm_sub_lt_one_iff.2 fun δ hδ => by
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [TeichmullerSeries.norm_le_one_iff.1 hx δ hδ, TeichmullerSeries.norm_le_one_iff.1 hy δ hδ]
  · exact h

theorem coeff_zero_eq_zero_iff {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) : x.coeff 0 = 0 ↔ ‖x‖ < 1 :=
  ⟨fun h => by simpa using norm_sub_lt_one_of_coeff_zero_eq (y := 0) hx (by simp) (h.trans (TeichmullerSeries.coeff_zero 0).symm),
    fun h => TeichmullerSeries.norm_lt_one_iff.1 h 0 le_rfl⟩

theorem norm_sub_teichmullerHom_coeff_zero_lt_one {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) : ‖x - TeichmullerSeries.teichmullerHom (x.coeff 0)‖ < 1 :=
  norm_sub_lt_one_of_coeff_zero_eq hx (TeichmullerSeries.norm_teichmullerHom_le_one _) (TeichmullerSeries.coeff_teichmullerHom_zero _).symm

theorem coeff_zero_mul {x y : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [← TeichmullerSeries.coeff_teichmullerHom_zero (x.coeff 0 * y.coeff 0), map_mul]
  refine coeff_zero_eq_of_norm_sub_lt_one (norm_sub_lt_of_lt_of_lt (b := x * TeichmullerSeries.teichmullerHom (y.coeff 0)) ?_ ?_)
  · rw [← mul_sub, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) (norm_sub_teichmullerHom_coeff_zero_lt_one hy)
  · rw [← sub_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_sub_teichmullerHom_coeff_zero_lt_one hx) (TeichmullerSeries.norm_teichmullerHom_le_one _)

theorem coeff_zero_add {x y : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := TeichmullerSeries.coeff_zero_add_of_norm_le_one hx hy

theorem coeff_zero_one : (1 : OfResidueField κ).coeff 0 = 1 := by
  rw [← map_one TeichmullerSeries.teichmullerHom, TeichmullerSeries.coeff_teichmullerHom_zero]

variable (κ) in
def integers : Subring (OfResidueField κ) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := norm_one.le
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

noncomputable def residue : integers κ →+* κ where
  toFun x := x.1.coeff 0
  map_one' := coeff_zero_one
  map_mul' x y := coeff_zero_mul x.2 y.2
  map_zero' := TeichmullerSeries.coeff_zero 0
  map_add' x y := coeff_zero_add x.2 y.2

instance instCompleteSpaceOfResidueField : CompleteSpace (OfResidueField κ) := SphericallyComplete.completeSpace_of_sphericallyComplete (ofResidueFieldSphericallyComplete κ)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
