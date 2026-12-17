import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CharacterSystemLift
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueLift
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueIntermediateField norm_evalCharacter_le_one_and_coeff_zero coeff_liftPolynomial liftPolynomial liftResidue liftResidue_one liftResidue_mem_and_coeff_zero_eq liftResidue_zero exists_lift_evalCharacter_system norm_det_eq_one_of_det_coeff_zero_ne_zero
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_zero_iff
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}

theorem exists_integral_lift_of_residue_system (p : ℕ) [Fact p.Prime] [CharP κ p] {e : ℕ} {a : Fin N → OfResidueField κ}
    (B : IntermediateField k₀ κ) (hBRF : B ≤ residueSubfield K a) (ψb : Fin e → Fin e ⊕ Fin e → κ[X])
    (Dv : Fin e → ℕ) (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (hB : ∀ l j, CoeffsMem (B : Set κ) (ψb l j))
    (h1 : IsUnit a₁) (h2 : IsUnit a₂) (hdeg : ∀ l j, (ψb l j).natDegree ≤ Dv l)
    (hlead : ∀ l j, (ψb l (Sum.inl j)).coeff (Dv l) = a₁ l j ^ p ^ Dv l ∧
      (ψb l (Sum.inr j)).coeff (Dv l) = a₂ l j ^ p ^ Dv l) (D : ℕ) (hD : ∀ l, Dv l ≤ D) :
    ∃ ψ : Fin e → Fin e ⊕ Fin e → (OfResidueField κ)[X],
      (∀ l j i, (ψ l j).coeff i ∈ adjoinParams K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
      (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
      ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
      ∀ z : Fin e ⊕ Fin e → OfResidueField κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖evalCharacter p (ψ l) z‖ < 1) →
        ∀ l, evalCharacter p (ψb l) (fun i => (z i).coeff 0) = 0 := by
  obtain ⟨ψ', hB', hdeg', hinr, hdet, hzero⟩ := exists_normalized_evalCharacter_system p B ψb Dv a₁ a₂ hB h1 h2 hdeg hlead D hD
  have hs : ∀ l j i, liftResidue K a ((ψ' l j).coeff i) ∈ adjoinParams K a ∧ ‖liftResidue K a ((ψ' l j).coeff i)‖ ≤ 1 ∧
      (liftResidue K a ((ψ' l j).coeff i)).coeff 0 = (ψ' l j).coeff i :=
    fun l j i => liftResidue_spec (hBRF (hB' l j i))
  refine ⟨fun l j => liftPolynomial K a (ψ' l j), fun l j i => ?_, fun l j => ?_, fun l j => ?_, ?_,
    fun z hz hlt l => ?_⟩
  · rw [coeff_liftPolynomial]; exact ⟨(hs l j i).1, (hs l j i).2.1⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_liftPolynomial, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg' l j) hn), liftResidue_zero]
  · dsimp only
    rw [coeff_liftPolynomial, hinr]
    split_ifs
    · exact liftResidue_one a
    · exact liftResidue_zero a
  · refine norm_det_eq_one_of_residue_det_ne_zero _ (fun l j => by rw [Matrix.of_apply, coeff_liftPolynomial]; exact (hs l _ D).2.1) ?_
    convert hdet using 3
    ext l j
    simp only [Matrix.of_apply, coeff_liftPolynomial, (hs l _ D).2.2]
  · refine hzero _ (fun l' => ?_) l
    have hc := norm_evalCharacter_le_one_and_coeff_zero p (fun j => liftPolynomial K a (ψ' l' j)) (ψ' l')
      (fun j i => by rw [coeff_liftPolynomial]; exact (hs l' j i).2.1)
      (fun j i => by rw [coeff_liftPolynomial]; exact (hs l' j i).2.2) z hz
    rw [← hc.2]
    exact (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hc.1).2 (hlt l')

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
