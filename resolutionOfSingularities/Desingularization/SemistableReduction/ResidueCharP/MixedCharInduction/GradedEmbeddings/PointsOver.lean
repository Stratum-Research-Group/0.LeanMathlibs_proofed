import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PointsOverValuation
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ComposableMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding PreservesGradedClass RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.algebraicIndependent_of_isGaussPoint GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueField_grade_pointClass exists_isMove_of_isLegal isGradedTrivialFamily_of_preservesGradedClass isGaussPoint_of_isGaussTuple isIsometricPoint_of_mem_pointsOverValuation isLegal_move_of_algebraicIndependent isNear_of_pointClass_eq preservesValuation_of_mem_pointsOverValuation move_move_eq_of_add exists_move_ne_of_not_isClose normAbsoluteValue grade_pointClass_eq_of_hasSameLeadingTerms pointClass_eq_of_isNear letter_act_mem_pointsOverValuation mem_pointsOverValuation_of_isIsometricPoint mem_pointsOverValuation_of_preservesValuation val_mem_pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}

theorem isIsometricPoint_of_mem_pointsOver {P : K →ₐ[k] OfResidueField κ} (h : P ∈ pointsOver k κ (normAbsoluteValue K)) : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) P :=
  fun f => NNReal.eq (by rw [coe_nnnorm]; exact h f)

theorem mem_pointsOver_of_isIsometricPoint {P : K →ₐ[k] OfResidueField κ} (h : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) P) : P ∈ pointsOver k κ (normAbsoluteValue K) :=
  fun f => by have := congrArg NNReal.toReal (h f); rw [coe_nnnorm] at this; exact this

theorem preservesValuation_of_mem_pointsOver {P : K →ₐ[k] OfResidueField κ} (h : P ∈ pointsOver k κ (normAbsoluteValue K)) : PreservesValuation (normValuation (OfResidueField κ)) P :=
  fun f => NNReal.eq (by change ‖P f‖ = ‖(f : OfResidueField κ)‖; exact h f)

theorem mem_pointsOver_of_preservesValuation {P : K →ₐ[k] OfResidueField κ} (h : PreservesValuation (normValuation (OfResidueField κ)) P) : P ∈ pointsOver k κ (normAbsoluteValue K) :=
  fun f => by have := congrArg NNReal.toReal (h f); exact this

theorem val_mem_pointsOver : (K.val : K →ₐ[k] OfResidueField κ) ∈ pointsOver k κ (normAbsoluteValue K) := fun _ => rfl

theorem act_mem_pointsOver [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {e : ℕ}
    (ℓ : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e) {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K))
    {s : Fin e → OfResidueField κ} (hs : ∀ l, ‖s l‖ ≤ 1) : ℓ.act P s ∈ pointsOver k κ (normAbsoluteValue K) :=
  mem_pointsOver_of_isIsometricPoint (ExtensionTransfer.isIsometricPoint_act ℓ (isIsometricPoint_of_mem_pointsOver hP) hs)

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem grade_eq_of_hasSameLeadingTerms (hC : IsMoveSystemOfFamilies T S) {P Q : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K))
    (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) (h : HasSameLeadingTerms P Q) : S.xi (toPointClass P hP) = S.xi (toPointClass Q hQ) := by
  rw [hC.1, hC.1]
  exact Quotient.sound h

section
variable (hC : IsMoveSystemOfFamilies T S) (t : I) (j₀ : Fin N) (ℓ ℓi : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1)
  (hact : ∀ {b a' Q Q'}, Q ∈ pointsOver k κ (normAbsoluteValue K) → (T t).IsMove b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀])
include hC hact

theorem isGradedTrivialFamily_of_preservesGradedClass [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] (hgr : PreservesGradedClass ℓ) : S.IsGradedTrivialFamily t := by
  intro y b hb
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  have cB : (fun j => (TeichmullerSeries.teichmullerHom (b j)).coeff 0) = b := funext fun j => TeichmullerSeries.coeff_teichmullerHom_zero _
  obtain ⟨Q', hQ', hm, he⟩ := exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one (b j)) hQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  have e := hact hQ hm
  simp only [if_true] at e
  subst e
  exact (grade_eq_of_hasSameLeadingTerms hC hQ hQ' (hgr Q _ (isIsometricPoint_of_mem_pointsOver hQ) fun i => by
    fin_cases i; exact TeichmullerSeries.norm_teichmullerHom_le_one _)).symm

theorem move_move_eq_move_of_add (hadd : ∀ P s t, PreservesValuation (normValuation (OfResidueField κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      IsClose (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]))
    (y : PointClass k κ (normAbsoluteValue K)) (a a' a'' : Fin N → κ)
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a')) (hl : S.IsLegal y a'')
    (h0 : a'' j₀ = a j₀ + a' j₀) :
    S.mv (t, true) a' (S.mv (t, true) a y) = S.mv (t, true) a'' y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  have cC : ∀ b : Fin N → κ, (fun j => (TeichmullerSeries.teichmullerHom (b j)).coeff 0) = b :=
    fun b => funext fun j => TeichmullerSeries.coeff_teichmullerHom_zero _
  obtain ⟨Q₁, hQ₁, hm1, he1⟩ := exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one (a j)) hQ
    (by rw [cC]; exact hind.comp Sum.inl Sum.inl_injective)
  rw [cC] at he1
  obtain ⟨Q₂, hQ₂, hm2, he2⟩ := exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one (a' j)) hQ₁
    (by rw [cC, ← he1]; exact isLegal_move_of_algebraicIndependent t _ hind)
  rw [cC] at he2
  obtain ⟨M, hMj, hMne⟩ : ∃ M : Fin N → OfResidueField κ, M j₀ = TeichmullerSeries.teichmullerHom (a' j₀) + TeichmullerSeries.teichmullerHom (a j₀) ∧ ∀ j, j ≠ j₀ → M j = TeichmullerSeries.teichmullerHom (a'' j) :=
    ⟨Function.update (fun j => TeichmullerSeries.teichmullerHom (a'' j)) j₀ (TeichmullerSeries.teichmullerHom (a' j₀) + TeichmullerSeries.teichmullerHom (a j₀)), Function.update_self _ _ _,
      fun j h => Function.update_of_ne h _ _⟩
  have hM1 : ∀ j, ‖M j‖ ≤ 1 := fun j => by
    by_cases h : j = j₀
    · rw [h, hMj]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (TeichmullerSeries.norm_teichmullerHom_le_one _) (TeichmullerSeries.norm_teichmullerHom_le_one _))
    · rw [hMne j h]; exact TeichmullerSeries.norm_teichmullerHom_le_one _
  have cM : (fun j => (M j).coeff 0) = a'' := funext fun j => by
    by_cases h : j = j₀
    · rw [h, hMj, TeichmullerSeries.coeff_zero_add_of_norm_le_one (TeichmullerSeries.norm_teichmullerHom_le_one _) (TeichmullerSeries.norm_teichmullerHom_le_one _), TeichmullerSeries.coeff_teichmullerHom_zero, TeichmullerSeries.coeff_teichmullerHom_zero, h0, add_comm]
    · rw [hMne j h, TeichmullerSeries.coeff_teichmullerHom_zero]
  obtain ⟨Q₃, hQ₃, hm3, he3⟩ := exists_isMove_and_move_eq hC t true hM1 hQ (by rw [cM]; exact hl)
  rw [cM] at he3
  rw [he1, he2, he3]
  refine toPointClass_eq_of_isNear _ _ ?_
  have e1 := hact hQ hm1
  have e2 := hact hQ₁ hm2
  have e3 := hact hQ hm3
  simp only [if_true] at e1 e2 e3
  rw [e2, e1, e3, hMj]
  exact hadd Q _ _ (preservesValuation_of_mem_pointsOver hQ) (TeichmullerSeries.norm_teichmullerHom_le_one _) (TeichmullerSeries.norm_teichmullerHom_le_one _)

theorem exists_move_ne_of_not_isClose {a : Fin N → OfResidueField κ} (hG : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)
    (hne : ¬ IsClose K.val (ℓ.act K.val ![a j₀])) :
    ∃ y a', S.IsLegal y a' ∧ S.mv (t, true) a' y ≠ y := by
  have hg := isGaussPoint_of_isGaussTuple hG
  have hl : S.IsLegal (toPointClass K.val val_mem_pointsOver) (fun j => (a j).coeff 0) := by
    unfold MoveSystem.IsLegal; rw [residueField_grade_toPointClass hC]; exact CompatibleResidueGround.algebraicIndependent_of_isGaussPoint hg
  obtain ⟨Q', hQ', hm, he⟩ := exists_isMove_and_move_eq hC t true hg.1 val_mem_pointsOver hl
  refine ⟨_, _, hl, fun h => hne ?_⟩
  rw [he] at h
  have e := hact val_mem_pointsOver hm
  simp only [if_true] at e
  rw [← e]
  exact (isNear_of_toPointClass_eq h).symm

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
