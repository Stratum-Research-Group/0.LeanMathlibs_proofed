import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MovesAndPointClasses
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.algebraicIndependent_of_isGaussPoint GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueField_grade_pointClass exists_isMove_of_isLegal isGaussTuple_of_isGaussPoint isGaussPoint_of_isGaussTuple isLegal_of_isMove move_pointClass_of_isMove isClose_iff_isNear isNear_of_pointClass_eq normAbsoluteValue pointClass_eq_of_isNear
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding mem_pointsOverValuation_of_isMove isGaussPoint_of_isMove isNear_of_isMove
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}

theorem isClose_iff_isNear {P Q : K →ₐ[k] OfResidueField κ} : IsClose P Q ↔ IsNear P Q := Iff.rfl

theorem toPointClass_eq_of_isNear {P Q : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K))
    (h : IsNear P Q) : toPointClass P hP = toPointClass Q hQ := Subtype.ext (toNearQuotient_eq_iff.2 h)

theorem isNear_of_toPointClass_eq {P Q : K →ₐ[k] OfResidueField κ} {hP : P ∈ pointsOver k κ (normAbsoluteValue K)} {hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)}
    (h : toPointClass P hP = toPointClass Q hQ) : IsNear P Q := toNearQuotient_eq_iff.1 (congrArg Subtype.val h)

theorem isGaussTuple_of_isGaussPoint {P : K →ₐ[k] OfResidueField κ} {b : Fin N → OfResidueField κ} (h : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGaussPoint P b)
    (hb : ∀ i, ‖b i‖ = 1) : IsGaussTuple (normValuation (OfResidueField κ)) P b 1 := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · change ‖b i‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact hb i)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* OfResidueField κ) b f‖₊
    exact_mod_cast h.2 f d

theorem isGaussPoint_of_isGaussTuple {P : K →ₐ[k] OfResidueField κ} {b : Fin N → OfResidueField κ} (h : IsGaussTuple (normValuation (OfResidueField κ)) P b 1) :
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGaussPoint P b := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · have := h.1 i
    change ‖b i‖₊ = 1 at this
    rw [← coe_nnnorm, this]; simp
  · have := h.2 f d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* OfResidueField κ) b f‖₊ at this
    exact_mod_cast this

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem residueField_grade_toPointClass (hC : IsMoveSystemOfFamilies T S) (Q : K →ₐ[k] OfResidueField κ) (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) :
    S.L (S.xi (toPointClass Q hQ)) = hT.residueFieldOfPoint Q := SetLike.ext' (hC.2.1 Q hQ)

theorem isLegal_of_isMove (hC : IsMoveSystemOfFamilies T S) {i : I} {b : Bool} {A : Fin N → OfResidueField κ} {Q Q' : K →ₐ[k] OfResidueField κ}
    (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) (h : (T i).IsMove b A Q Q') :
    S.IsLegal (toPointClass Q hQ) (fun j => (A j).coeff 0) := by
  unfold MoveSystem.IsLegal
  rw [residueField_grade_toPointClass hC]
  exact CompatibleResidueGround.algebraicIndependent_of_isGaussPoint (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isGaussPoint_of_isMove h)

theorem move_toPointClass_of_isMove (hC : IsMoveSystemOfFamilies T S) {i : I} {b : Bool} {A : Fin N → OfResidueField κ} {Q Q' : K →ₐ[k] OfResidueField κ}
    (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) (h : (T i).IsMove b A Q Q') :
    S.mv (i, b) (fun j => (A j).coeff 0) (toPointClass Q hQ) = toPointClass Q' (mem_pointsOver_of_isMove h) := by
  obtain ⟨Q'', hQ'', h1, h2⟩ := hC.2.2.2.2 i b Q hQ A (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isGaussPoint_of_isMove h).1 (isLegal_of_isMove hC hQ h)
  rw [h2]
  exact toPointClass_eq_of_isNear _ _ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isNear_of_isMove h1 h (IsNear.refl Q) fun _ => rfl)

theorem exists_isMove_and_move_eq (hC : IsMoveSystemOfFamilies T S) (i : I) (b : Bool) {A : Fin N → OfResidueField κ} (hA : ∀ j, ‖A j‖ ≤ 1)
    {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) (hL : S.IsLegal (toPointClass Q hQ) (fun j => (A j).coeff 0)) :
    ∃ Q' hQ', (T i).IsMove b A Q Q' ∧ S.mv (i, b) (fun j => (A j).coeff 0) (toPointClass Q hQ) = toPointClass Q' hQ' :=
  hC.2.2.2.2 i b Q hQ A hA hL

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
