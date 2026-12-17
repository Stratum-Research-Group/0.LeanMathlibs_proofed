import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open Polynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_single_of_ne RealHahnSeriesField.coeff_single_same RealHahnSeriesField.single
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer hiding exists_coeff_not_mem_forall_lt_mem
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
variable {κ₀ κ : Type*} [Field κ₀] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra κ₀ κ]

theorem exists_least_coeff_not_mem {A : Set κ} (h0 : (0 : κ) ∈ A) {b : OfResidueField κ} (h : ¬ ∀ γ, b.coeff γ ∈ A) :
    ∃ γ, b.coeff γ ∉ A ∧ ∀ δ < γ, b.coeff δ ∈ A := by
  have hw : {γ | b.coeff γ ∉ A}.IsWF :=
    b.isWF_support.mono fun γ hγ e => hγ (by rw [e]; exact h0)
  have hn : {γ | b.coeff γ ∉ A}.Nonempty := not_forall.1 h
  refine ⟨hw.min hn, hw.min_mem hn, fun δ hδ => ?_⟩
  by_contra hc
  exact hw.not_lt_min hn hc hδ

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
