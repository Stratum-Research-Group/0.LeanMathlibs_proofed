import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SemiInvariantMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilyAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ComposableMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationImmediate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterEquivariantLipschitz
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.RealHahnSeriesOrder
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.HahnFieldOrder
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystemExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordExtensionSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FiberMoveRelation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RelationStabilizerNilpotence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SemiInvariantCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedTrivialFamilyCriteria
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ComposableMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueLift
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IntegralLiftOfResidueSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointsOver
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordActionFold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CloseActionCommutation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.StabilizerFlatRank
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueField_grade_pointClass residueIntermediateField coeff_zero_mem_residueIntermediateField isTranslate_of_gaussPointFamily_isMove exists_move_apply_eq_mul_of_isSemiInvariant gaussPointFamily apply_foldl_act_eq_of_act_apply_eq apply_foldr_act_eq_of_act_apply_eq gaussPointFamily_isMove_of_isTranslate preservesGradedClass_of_areInverseLetters isGradedTrivialFamily_of_preservesGradedClass isGradedTrivialFamily_of_actsTriviallyOnGraded gaussPointFamily_shape_of_algClosed isGaussPoint_of_isGaussTuple isIsometricPoint_of_mem_pointsOverValuation exists_lift_evalCharacter_system isClose_act_act_add isClose_act_isMove_of_commute isClose_act_isMove_of_move_eq isClose_act_of_lipschitz exists_not_isClose_act preservesValuation_of_mem_pointsOverValuation residueIntermediateField_val_le move_move_eq_of_add exists_move_ne_of_not_isClose hasComposableMoves_of_hasGroupLaw trdeg_henselization_finite trdeg_finite normAbsoluteValue mem_pointsOverValuation_of_preservesValuation val_mem_pointsOverValuation
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
universe u

theorem existsEquivariantMultiLetter_of_existsOneParameterWordFlow (hExistsOneParameterWordFlow : ExistsOneParameterWordFlow.{u, u, 0})
    (hSp : ExistsWordExtensionSpecializingToLetters.{u, 0}) (hL : LetterEquivariantLipschitzComp.{u}) (hB : IsLargeAndComplete.{u}) (hExistsMoveSystemOfFamilies : ExistsMoveSystemOfFamilies.{u, u, 0, u}) : ExistsEquivariantMultiLetter.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hinf hH K hValuedFunctionField N a hG n FF hGrp t₀ j₀ sd
  haveI : Infinite kk := inferInstance
  haveI hTw : CompatibleResidueGround kk gr.Eb κ := hH.exists_residue_lift
  haveI : ExponentsInValueGroup gr.Eb κ := hH.forall_rat_exists_order_eq
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  obtain ⟨hBig, hcomp⟩ := hB kk gr κ p hinf hH
  haveI := hcomp
  haveI : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap kk κ).injective p
  haveI : Algebra.EssFiniteType gr.Eb K := hValuedFunctionField.1
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (OfResidueField κ) (normValuation (OfResidueField κ)) := Or.inr hBig.ground
  have hb := HenselianValuations.henselizationIsImmediateField_of_isAdmissibleBase hw
  obtain ⟨⟨E, hE⟩, hsub, -⟩ := hb (adjoinParams K a)
  have hKE : adjoinParams K a ≤ E := fun x hx => by rw [← SetLike.mem_coe, hE]; exact hsub hx
  have hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε := fun x hx ε hε => by
    rw [← SetLike.mem_coe, hE] at hx
    obtain ⟨c, hc, hxc⟩ := hx.2 ⟨ε, hε.le⟩ hε
    exact ⟨c, hc, hxc⟩
  have h3 := HenselianValuations.henselizationGeneratedByHenselRoot_of_isAdmissibleBase hw hb
  set T : Fin n → GaussPointFamily gr.Eb E (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K) N := fun t => familyOfHenselization E hE hKE hd hG (FF t) with hT
  have hKfin := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.trdeg_finite (K := K)
  obtain ⟨nK, hnK⟩ : ∃ nK : ℕ, Algebra.trdeg gr.Eb K ≤ nK := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hKfin
    exact ⟨m, hm.le⟩
  have hextE : ∀ σ : E →ₐ[gr.Eb] OfResidueField κ, (∀ z, ‖σ z‖ = ‖(z : OfResidueField κ)‖) →
      ∃ j : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z :=
    hBig.ext E (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.trdeg_henselization_finite E hE hKE)
  have htrK : ∀ Q ∈ pointsOver gr.Eb κ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K), ∃ g : isometries gr.Eb (OfResidueField κ), ∀ f : K, (g : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ) f = Q f :=
    fun Q hQ => by
      obtain ⟨j, hj1, hj2⟩ := hBig.ext K hKfin Q (fun z => hQ z)
      exact ⟨⟨j, hj1⟩, hj2⟩
  obtain ⟨S, hs1, hs2, hs3, hs4, hs5, hNil⟩ :=
    hExistsMoveSystemOfFamilies kk gr.Eb K κ p hTw inferInstance nK hnK hinf (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K) (Fin n) N (fun _ => E) T
  have hC : IsMoveSystemOfFamilies T S := ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hTA : ∀ t {b a' Q Q'}, (T t).IsMove b a' Q Q' → (FF t).IsTranslate b a' Q Q' :=
    fun t _ _ _ _ h => isTranslate_of_familyOfHenselization_isMove E hE hKE hd hG hextE h
  have hAT : ∀ t {b a' Q Q'}, (FF t).IsTranslate b a' Q Q' → (T t).IsMove b a' Q Q' :=
    fun t _ _ _ _ h => familyOfHenselization_isMove_of_isTranslate E hE hKE hd hG h
  have hGrpS : ∀ t, S.HasComposableMoves t := fun t => Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.hasComposableMoves_of_hasGroupLaw hC t (FF t) (hGrp t) (hTA t) htrK
  have hact : ∀ {b a' Q Q'}, Q ∈ pointsOver gr.Eb κ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K) → (T t₀).IsMove b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun hQ h => sd.act_eq _ _ _ _ (preservesValuation_of_mem_pointsOver hQ) (hTA t₀ h)
  have hgrT := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isGradedTrivialFamily_of_preservesGradedClass hC t₀ j₀ sd.ℓ sd.ℓi hact sd.gr
  obtain ⟨R⟩ := nonemptyRhoOfAdditiveNotNull kk κ _ _ _ (Fin n) N nK S hinf t₀ j₀ hgrT
    (move_move_eq_move_of_add hC t₀ j₀ sd.ℓ sd.ℓi hact sd.add) (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.exists_move_ne_of_not_isClose hC t₀ j₀ sd.ℓ sd.ℓi hact hG sd.ne)
  have hHens : ∀ t, (T t).HasHenselianShape := fun t => familyOfHenselization_hasHenselianShape E hE hKE hd hG (FF t) h3
  have hgri : PreservesGradedClass sd.ℓi := preservesGradedClass_of_isInverseLetter sd.gr sd.inv
  have hvv : ∀ f, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K f = restrictValuation (normValuation (OfResidueField κ)) K f := fun f => rfl
  have hr : ∃ r : K, r ≠ 0 ∧ restrictValuation (normValuation (OfResidueField κ)) K r < 1 := by
    obtain ⟨x, hx0, hx1⟩ := hValuedFunctionField.2.2
    have hx : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  haveI : Nonempty (PointClass gr.Eb κ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K)) := ⟨toPointClass K.val val_mem_pointsOver⟩
  obtain ⟨M, sh, u, h, hExt, e, α, Θb, hX, he1, hα, hΘ, hadd, hne, hcomm, hψ⟩ :=
    hExistsOneParameterWordFlow kk κ _ _ _ (Fin n) p N nK S hinf hGrpS hNil t₀ j₀ R
      (fun M sh u h => SpecializationIsLetter (restrictValuation (normValuation (OfResidueField κ)) K) T t₀ S M u h)
      (fun M sh hBal hgen => hSp kk gr.Eb K κ hTw hinf (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K) (restrictValuation (normValuation (OfResidueField κ)) K) hvv hr (Fin n) N nK
        (fun _ => E) T S hC hHens t₀ j₀ R sd.ℓ sd.ℓi sd.gr hgri
        (fun b a' Q Q' hQ hm => hact hQ hm) M sh hBal hgen)
  choose ℓ ℓi hgl hgli hinvl hstep hsemi using fun j => hX (α j) (fun y₀ => hα y₀ j)
  obtain ⟨hEL, hcompL⟩ := hL gr.Eb K κ (restrictValuation (normValuation (OfResidueField κ)) K)
  obtain ⟨Θ, Θi, hgΘ, hgΘi, hinvΘ, hfoldΘ⟩ := hcompL e ℓ ℓi fun i => ⟨hgl i, hgli i, hinvl i⟩
  have hfold : ∀ P s, IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P :=
    fun P s hP hs => (hfoldΘ P s hP hs).1
  refine ⟨e, Θ, Θi, he1, hgΘ, hgΘi, hinvΘ, fun g hg P s hP hs =>
    ⟨(hEL e Θ).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs,
      (hEL e Θi).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs⟩,
    fun P Q s s' hP hn hs hs' => ⟨Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isClose_act_of_lipschitz Θ (hEL e Θ).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs',
      Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isClose_act_of_lipschitz Θi (hEL e Θi).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs'⟩,
    fun P s c hP hs hc => Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isClose_act_act_add hExt α hα Θb hΘ ℓ hstep Θ hfold hadd (mem_pointsOver_of_preservesValuation hP) s c hs hc,
    fun P hP => Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.exists_not_isClose_act hExt α hα Θb hΘ ℓ hstep Θ hfold hne (mem_pointsOver_of_preservesValuation hP),
    fun t hgt Q a' s Q₁ Q₂ hQ hs h1 h2 => isClose_act_move_comm_of_isGradedTrivialFamily hExt α hα Θb hΘ ℓ hstep Θ hfold hC t
      (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isGradedTrivialFamily_of_actsTriviallyOnGraded hC t (FF t) hgt (hTA t)) hcomm (mem_pointsOver_of_preservesValuation hQ) hs (hAT t h1) (hAT t h2),
    fun f hsm hfix P s hP hs => ?_, ?_⟩
  · have hχ : ∀ t, ∃ χ : (Fin N → OfResidueField κ) → OfResidueField κ, ∀ Q ∈ pointsOver gr.Eb κ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.normAbsoluteValue K), ∀ a' Q',
        (T t).IsMove true a' Q Q' → Q' f = Q f * χ a' :=
      fun t => exists_character_of_isSemiInvariant E hE hKE hd hG (FF t) (hsm t)
    have hΦ : (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f := Subtype.ext hfix
    refine ⟨?_, ?_⟩
    · rw [hfold P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs]
      exact foldr_act_apply_eq_of_act_apply_eq ℓ s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').1) _
        (mem_pointsOver_of_preservesValuation hP)
    · rw [(hfoldΘ P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs).2]
      exact foldl_act_apply_eq_of_act_apply_eq ℓi s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').2) _
        (mem_pointsOver_of_preservesValuation hP)
  · have hLeg : S.IsLegal (toPointClass K.val val_mem_pointsOver) (fun j => (a j).coeff 0) := by
      unfold MoveSystem.IsLegal; rw [residueField_grade_toPointClass hC]; exact CompatibleResidueGround.algebraicIndependent_of_isGaussPoint (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isGaussPoint_of_isGaussTuple hG)
    choose ψb Dv a₁ a₂ Cg hCoef hu1 hu2 hdeg hlead hconn hzC hcC using
      fun t => hψ t (toPointClass K.val val_mem_pointsOver) _ hLeg
    refine ⟨Finset.univ.sup fun t => Finset.univ.sup (Dv t), fun t => ?_⟩
    have hD : ∀ l, Dv t l ≤ Finset.univ.sup fun t => Finset.univ.sup (Dv t) := fun l =>
      (Finset.le_sup (f := Dv t) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (Dv t)) (Finset.mem_univ t))
    have hBRF : (S.L (S.xi (toPointClass K.val val_mem_pointsOver)) ⊔ adjoin kk (range fun j => (a j).coeff 0) :
        IntermediateField kk κ) ≤ residueSubfield K a :=
      sup_le (by rw [residueField_grade_toPointClass hC]; exact residueFieldOfPoint_le_residueSubfield a)
        (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact coeff_zero_param_mem_residueSubfield (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily.isGaussPoint_of_isGaussTuple hG).1 i))
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_integral_lift_of_residue_system p _ hBRF (ψb t) (Dv t) (a₁ t) (a₂ t)
      (hCoef t) (hu1 t) (hu2 t) (hdeg t) (hlead t) _ hD
    refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, fun z hz hlt Q₁ Q₂ h1 h2 => ?_⟩
    have hmem := (hzC t _).1 (hψ5 z hz hlt)
    have hcm := hcC t _ (toPointClass K.val val_mem_pointsOver) hmem rfl
    exact isClose_act_move_comm_of_class_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hC t val_mem_pointsOver
      (s := fun j => z (Sum.inl j)) (s' := fun j => z (Sum.inr j)) (fun j => hz _) (fun j => hz _)
      hcm (hAT t h1) (hAT t h2)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
