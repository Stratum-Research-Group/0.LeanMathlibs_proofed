import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleRescaling
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding isGaussPoint_restrictPoint_of_isGaussTuple isGaussTuple_mul_of_norm_eq_one
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

theorem isGaussPoint_of_isGaussTuple_one {M : IntermediateField k (OfResidueField κ)} {N : ℕ} {b : Fin N → OfResidueField κ}
    (hG : IsGaussTuple (normValuation (OfResidueField κ)) M.val b (fun _ => 1)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint M.val (restrictValuation (normValuation (OfResidueField κ)) M).integer) b := by
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  refine ⟨fun i => by rw [hb]; simp, fun p d => ?_⟩
  have h1 := (norm_le_norm_eval₂_of_isGaussTuple hG).2 (p.map (restrictValuation (normValuation (OfResidueField κ)) M).integer.subtype) d
  rw [coeff_map, eval₂_map] at h1
  have hm : ‖∏ i, b i ^ d i‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hb]; simp
  rw [hm, mul_one] at h1
  exact h1

theorem isGaussTuple_mul_of_norm_eq_one {K L : IntermediateField k (OfResidueField κ)} (hKL : K ≤ L) {u c : OfResidueField κ} {ρ : ℝ≥0}
    (hc : c ∈ L) (hc1 : ‖c‖ = 1) (hu : IsGaussTuple (normValuation (OfResidueField κ)) L.val ![u] (fun _ => ρ)) :
    IsGaussTuple (normValuation (OfResidueField κ)) K.val ![u * c] (fun _ => ρ) := by
  classical
  have hun : ‖u‖ = ρ := (norm_le_norm_eval₂_of_isGaussTuple hu).1 0
  refine isGaussTuple_of_norm_le (fun i => by rw [Subsingleton.elim i 0]; simp [norm_mul, hc1, hun]) fun p d => ?_
  let p' : MvPolynomial (Fin 1) L := ∑ d' ∈ p.support,
    monomial d' (IntermediateField.inclusion hKL (p.coeff d') * (⟨c, hc⟩ : L) ^ (d' 0))
  have hcoeff : p'.coeff d = IntermediateField.inclusion hKL (p.coeff d) * (⟨c, hc⟩ : L) ^ (d 0) := by
    simp only [p', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]; simp
  have heval : eval₂ (L.val : L →+* OfResidueField κ) ![u] p' = eval₂ (K.val : K →+* OfResidueField κ) ![u * c] p := by
    simp only [p']
    rw [eval₂_sum, eval₂_eq_sum_support K.val]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_one,
      Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, map_mul, map_pow, RingHom.coe_coe, AlgHom.coe_toRingHom,
      IntermediateField.coe_val, IntermediateField.coe_inclusion]
    rw [mul_pow]; ring
  have h1 := (norm_le_norm_eval₂_of_isGaussTuple hu).2 p' d
  rw [heval, hcoeff] at h1
  have e1 : ‖L.val (IntermediateField.inclusion hKL (p.coeff d) * (⟨c, hc⟩ : L) ^ (d 0))‖ =
      ‖K.val (p.coeff d)‖ := by
    rw [map_mul, map_pow, norm_mul, norm_pow]
    simp only [IntermediateField.coe_val, IntermediateField.coe_inclusion]
    rw [hc1, one_pow, mul_one]
  have e2 : ‖∏ i, (![u * c] : Fin 1 → OfResidueField κ) i ^ d i‖ = ‖∏ i, (![u] : Fin 1 → OfResidueField κ) i ^ d i‖ := by
    rw [Fin.prod_univ_one, Fin.prod_univ_one, norm_pow, norm_pow]
    simp only [Matrix.cons_val_zero]
    rw [norm_mul, hc1, mul_one]
  rw [e1] at h1
  rwa [e2]

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
