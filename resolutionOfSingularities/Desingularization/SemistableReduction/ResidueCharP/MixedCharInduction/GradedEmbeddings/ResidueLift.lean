import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueLift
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.norm_C_le_one CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueIntermediateField coeff_zero_mem_residueIntermediateField exists_evalAdditive_mem_integerSubring norm_evalCharacter_le_one_and_coeff_zero coeff_liftPolynomial liftPolynomial liftResidue liftResidue_one liftResidue_mem_and_coeff_zero_eq liftResidue_zero norm_det_eq_one_of_det_coeff_zero_ne_zero residueIntermediateField_val_le
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding integerSubring coeff_zero_eq_zero_iff coeff_zero_mul coeff_zero_one residueMap
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}

variable (K) in
noncomputable def residueSubfield (a : Fin N → OfResidueField κ) : IntermediateField k₀ κ where
  carrier := {c | ∃ x ∈ adjoinParams K a, ‖x‖ ≤ 1 ∧ x.coeff 0 = c}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, mul_mem hx hy, by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hy1,
      Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hx1 hy1⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, add_mem hx hy, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hy1),
      coeff_zero_add hx1 hy1⟩
  algebraMap_mem' c := ⟨algebraMap k (OfResidueField κ) (hT.residueLift c), IntermediateField.algebraMap_mem _ _, hT.norm_algebraMap_residueLift_le_one c, hT.coeff_zero_algebraMap_groundLift c⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h0 : x.coeff 0 = 0
    · exact ⟨0, zero_mem _, by simp, by rw [h0, inv_zero]; exact TeichmullerSeries.coeff_zero 0⟩
    · have hx1' : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 fun h => h0 ((Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hx1).2 h))
      have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx1', inv_one]
      refine ⟨x⁻¹, inv_mem hx, hxi, ?_⟩
      have e := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hx1 hxi
      rw [mul_inv_cancel₀ (fun h => by rw [h, norm_zero] at hx1'; exact zero_ne_one hx1'),
        Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_one] at e
      exact eq_inv_of_mul_eq_one_right e.symm

theorem residueFieldOfPoint_le_residueSubfield (a : Fin N → OfResidueField κ) : hT.residueFieldOfPoint K.val ≤ residueSubfield K a := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, (le_sup_left : K ≤ adjoinParams K a) f.2, hf, rfl⟩

theorem coeff_zero_param_mem_residueSubfield {a : Fin N → OfResidueField κ} (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin N) : (a i).coeff 0 ∈ residueSubfield K a :=
  ⟨a i, (le_sup_right : adjoin k (range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩), ha i, rfl⟩

variable (K) in
noncomputable def liftResidue (a : Fin N → OfResidueField κ) (c : κ) : OfResidueField κ := by
  classical
  exact if hc : c ∈ residueSubfield K a ∧ c ≠ 0 ∧ c ≠ 1 then Classical.choose hc.1 else if c = 1 then 1 else 0

theorem liftResidue_zero (a : Fin N → OfResidueField κ) : liftResidue K a 0 = 0 := by simp [liftResidue]

theorem liftResidue_one (a : Fin N → OfResidueField κ) : liftResidue K a 1 = 1 := by simp [liftResidue]

theorem liftResidue_spec {a : Fin N → OfResidueField κ} {c : κ} (hc : c ∈ residueSubfield K a) :
    liftResidue K a c ∈ adjoinParams K a ∧ ‖liftResidue K a c‖ ≤ 1 ∧ (liftResidue K a c).coeff 0 = c := by
  classical
  by_cases h0 : c = 0
  · subst h0; rw [liftResidue_zero]; exact ⟨zero_mem _, by simp, TeichmullerSeries.coeff_zero 0⟩
  by_cases h1 : c = 1
  · subst h1; rw [liftResidue_one]; exact ⟨one_mem _, by simp, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_one⟩
  have hc' : c ∈ residueSubfield K a ∧ c ≠ 0 ∧ c ≠ 1 := ⟨hc, h0, h1⟩
  have e : liftResidue K a c = Classical.choose hc'.1 := by simp only [liftResidue, dif_pos hc']
  rw [e]
  exact Classical.choose_spec hc'.1

variable (K) in
noncomputable def liftPolynomial (a : Fin N → OfResidueField κ) (q : κ[X]) : (OfResidueField κ)[X] :=
  ∑ i ∈ q.support, C (liftResidue K a (q.coeff i)) * X ^ i

theorem coeff_liftPolynomial (a : Fin N → OfResidueField κ) (q : κ[X]) (n : ℕ) :
    (liftPolynomial K a q).coeff n = liftResidue K a (q.coeff n) := by
  classical
  simp only [liftPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftResidue_zero]

theorem exists_integers_evalAdditive_residue (p : ℕ) {c : (OfResidueField κ)[X]} {c' : κ[X]} (hc : ∀ i, ‖c.coeff i‖ ≤ 1)
    (hc' : ∀ i, (c.coeff i).coeff 0 = c'.coeff i) {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) :
    ∃ y : integers κ, (y : OfResidueField κ) = evalAdditive p c x ∧ residue y = evalAdditive p c' (x.coeff 0) := by
  set d := max c.natDegree c'.natDegree + 1
  refine ⟨∑ i ∈ Finset.range d, (⟨c.coeff i, hc i⟩ : integers κ) * ⟨x, hx⟩ ^ p ^ i, ?_, ?_⟩
  · rw [evalAdditive, sum_over_range' c (f := fun i a => a * x ^ p ^ i) (fun n => zero_mul _) d (by omega)]
    change (integers κ).subtype _ = _
    simp [map_sum]
  · rw [evalAdditive, sum_over_range' c' (f := fun i a => a * x.coeff 0 ^ p ^ i) (fun n => zero_mul _) d
      (by omega), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    change (c.coeff i).coeff 0 * x.coeff 0 ^ p ^ i = _
    rw [hc']

theorem norm_evalCharacter_le_one_and_coeff_zero (p : ℕ) {ι : Type*} [Fintype ι] (χ : ι → (OfResidueField κ)[X]) (χ' : ι → κ[X])
    (hc : ∀ j i, ‖(χ j).coeff i‖ ≤ 1) (hc' : ∀ j i, ((χ j).coeff i).coeff 0 = (χ' j).coeff i)
    (z : ι → OfResidueField κ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖evalCharacter p χ z‖ ≤ 1 ∧ (evalCharacter p χ z).coeff 0 = evalCharacter p χ' (fun j => (z j).coeff 0) := by
  choose y hy1 hy2 using fun j => exists_integers_evalAdditive_residue (κ := κ) p (hc j) (hc' j) (hz j)
  have e : evalCharacter p χ z = ((∑ j, y j : integers κ) : OfResidueField κ) := by
    rw [evalCharacter]
    change _ = (integers κ).subtype _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (hy1 j).symm
  refine ⟨by rw [e]; exact (∑ j, y j).2, ?_⟩
  rw [e]
  change residue _ = _
  rw [map_sum, evalCharacter]
  exact Finset.sum_congr rfl fun j _ => hy2 j

theorem norm_det_eq_one_of_residue_det_ne_zero {e : ℕ} (M : Matrix (Fin e) (Fin e) (OfResidueField κ)) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (h : (Matrix.of fun i j => (M i j).coeff 0).det ≠ 0) : ‖M.det‖ = 1 := by
  set MO : Matrix (Fin e) (Fin e) (integers κ) := fun i j => ⟨M i j, hM i j⟩
  have e1 : M.det = (integers κ).subtype MO.det := by
    rw [RingHom.map_det]; rfl
  have e2 : residue MO.det = (Matrix.of fun i j => (M i j).coeff 0).det := by
    rw [RingHom.map_det]; rfl
  have h1 : ‖M.det‖ ≤ 1 := by rw [e1]; exact MO.det.2
  refine le_antisymm h1 (not_lt.1 fun hlt => h ?_)
  rw [← e2]
  have hlt' := hlt
  rw [e1] at hlt'
  exact (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff (by exact MO.det.2)).2 hlt'

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
