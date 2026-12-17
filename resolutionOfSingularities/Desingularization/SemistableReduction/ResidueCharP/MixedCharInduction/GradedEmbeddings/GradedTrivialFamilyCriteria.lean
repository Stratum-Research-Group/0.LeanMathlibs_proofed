import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassPreservation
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueLift
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IntegralLiftOfResidueSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointsOver
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordActionFold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CloseActionCommutation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding PreservesGradedClass RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one AreInverseLetters IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding exists_isMove_of_isLegal preservesGradedClass_of_areInverseLetters isGradedTrivialFamily_of_actsTriviallyOnGraded isIsometricPoint_of_mem_pointsOverValuation isClose_act_of_lipschitz trdeg_henselization_finite trdeg_finite trdeg_sup_adjoin_le normAbsoluteValue normAbsoluteValue_apply grade_pointClass_eq_of_hasSameLeadingTerms letter_act_mem_pointsOverValuation mem_pointsOverValuation_of_isIsometricPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}

theorem trdeg_sup_adjoin_le (L : IntermediateField k (OfResidueField κ)) (s : Finset (OfResidueField κ)) :
    Algebra.trdeg k (L ⊔ adjoin k (s : Set (OfResidueField κ)) : IntermediateField k (OfResidueField κ)) ≤
      Algebra.trdeg k L + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : L ⊔ adjoin k ((∅ : Finset (OfResidueField κ)) : Set (OfResidueField κ)) = L := by simp
    rw [e]; simp
  | insert a s ha ih =>
    have e : L ⊔ adjoin k ((insert a s : Finset (OfResidueField κ)) : Set (OfResidueField κ)) =
        (L ⊔ adjoin k (s : Set (OfResidueField κ))) ⊔ k⟮a⟯ := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm (adjoin k {a}), ← sup_assoc]
    rw [e, Finset.card_insert_of_notMem ha]
    refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_sup_adjoin_le _ a).trans ?_
    push_cast
    rw [← add_assoc]
    exact add_le_add ih le_rfl

theorem trdeg_finite [Algebra.EssFiniteType k K] : Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem trdeg_henselization_finite [Algebra.EssFiniteType k K] {a : Fin N → OfResidueField κ} (E : IntermediateField k (OfResidueField κ))
    (hE : (E : Set (OfResidueField κ)) = henselization (normValuation (OfResidueField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E) :
    Algebra.trdeg k E < Cardinal.aleph0 := by
  classical
  rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.trdeg_eq_of_isIntegral hKE fun b hb => by
    rw [← SetLike.mem_coe, hE] at hb; exact hb.1.isIntegral]
  have e : adjoinParams K a = K ⊔ adjoin k ((Finset.univ.image a : Finset (OfResidueField κ)) : Set (OfResidueField κ)) := by
    simp [adjoinParams, Set.image_univ]
  rw [e]
  refine lt_of_le_of_lt (trdeg_sup_adjoin_le K _) ?_
  exact Cardinal.add_lt_aleph0 trdeg_finite Cardinal.natCast_lt_aleph0

theorem isClose_act_of_lipschitz [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {e : ℕ}
    (ℓ : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e)
    (hlip : ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) P →
      (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
      ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖)
    {P Q : K →ₐ[k] OfResidueField κ} {s s' : Fin e → OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (hn : IsClose P Q)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ < 1) : IsClose (ℓ.act P s) (ℓ.act Q s') := by
  obtain ⟨θ, hθ, hθf⟩ := hn
  set θs : ℝ := ((Finset.univ.sup fun i => ‖s' i - s i‖₊ : ℝ≥0) : ℝ) with hθsd
  have hθs : θs < 1 := by
    have : (Finset.univ.sup fun i => ‖s' i - s i‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by
        have := hs' i; rw [← coe_nnnorm] at this; exact_mod_cast this
    exact_mod_cast this
  have hle : ∀ i, ‖s' i - s i‖ ≤ θs := fun i => by
    rw [← coe_nnnorm, hθsd, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i => ‖s' i - s i‖₊) (Finset.mem_univ i)
  set θ' := max (max θ θs) 0
  have hθ'1 : θ' < 1 := max_lt (max_lt hθ hθs) one_pos
  refine ⟨θ', hθ'1, fun f => ?_⟩
  have h1 := hlip θ' P Q s s' (le_max_right _ _) hθ'1 (isIsometricPoint_of_mem_pointsOver hP)
    (fun f => (hθf f).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))) hs
    (fun i => (hle i).trans (le_max_of_le_left (le_max_right _ _))) f
  have h2 : ‖ℓ.act P s f‖ = ‖P f‖ := by rw [act_mem_pointsOver ℓ hP hs f, hP f]
  rw [h2]; exact h1

theorem preservesGradedClass_of_isInverseLetter [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {e : ℕ}
    {ℓ ℓi : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e} (hg : PreservesGradedClass ℓ) (hi : IsInverseLetter ℓ ℓi) : PreservesGradedClass ℓi :=
  fun P s hP hs => by
    have hP' : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) (ℓi.act P s) :=
      isIsometricPoint_of_mem_pointsOver (act_mem_pointsOver ℓi (mem_pointsOver_of_isIsometricPoint hP) hs)
    have := hg _ s hP' hs
    rw [(hi P s hP hs).2] at this
    exact this.symm

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem isGradedTrivialFamily_of_actsTriviallyOnGraded (hC : IsMoveSystemOfFamilies T S) (t : I) {a : Fin N → OfResidueField κ} (Φ : ParameterFamily K a)
    (hΦ : Φ.ActsTriviallyOnGraded) (hT : ∀ {b a' Q Q'}, (T t).IsMove b a' Q Q' → Φ.IsTranslate b a' Q Q') :
    S.IsGradedTrivialFamily t := by
  intro y b hb
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  have cB : (fun j => (TeichmullerSeries.teichmullerHom (b j)).coeff 0) = b := funext fun j => TeichmullerSeries.coeff_teichmullerHom_zero _
  obtain ⟨Q', hQ', hm, he⟩ :=
    exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one (b j)) hQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  refine (grade_eq_of_hasSameLeadingTerms hC hQ hQ' fun f hf => ?_).symm
  obtain ⟨j, hj1, hj2, -, hj4⟩ := hT hm
  rw [hj4, ← hj2, if_pos rfl, ← map_sub, hj1, hj2, hQ f, normAbsoluteValue_apply]
  exact hΦ f f.2 (by simpa using hf)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
