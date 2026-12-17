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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.RationalOrderRealization
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
universe u

theorem existsEquivariantTranslationAction_of_oneParameterWordFlow (hExistsOneParameterWordFlow : ExistsOneParameterWordFlow.{u, u, 0})
    (hSp : ExistsWordSpecializationTwoGrounds.{u, 0}) (hL : LetterEquivariantLipschitzAnyAlgebra.{u}) (hB : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hExistsConcreteSystem : ExistsConcreteSystem.{u, u, 0, u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.ExistsEquivariantTranslationAction.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH K hValFieldFinite N a hG n FF hGrp t₀ j₀ sd
  haveI : Infinite kk := inferInstance
  haveI hTw : CoeffsInBaseField kk gr.Eb κ := hH.coefficientCompatibility
  haveI : SupportInValueGroup gr.Eb κ := hH.exists_order_eq_of_rat
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  obtain ⟨hBig, hcomp⟩ := hB kk gr κ p hinf hH
  haveI := hcomp
  haveI : IsAlgClosed (RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap kk κ).injective p
  haveI : Algebra.EssFiniteType gr.Eb K := hValFieldFinite.1
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (RealHahnSeriesField κ) (normValuation (RealHahnSeriesField κ)) := Or.inr hBig.ground
  have hb := HenselianValuations.henselizationIsImmediateField_of_isAdmissibleBase hw
  obtain ⟨⟨E, hE⟩, hsub, -⟩ := hb (adjoinParams K a)
  have hKE : adjoinParams K a ≤ E := fun x hx => by rw [← SetLike.mem_coe, hE]; exact hsub hx
  have hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε := fun x hx ε hε => by
    rw [← SetLike.mem_coe, hE] at hx
    obtain ⟨c, hc, hxc⟩ := hx.2 ⟨ε, hε.le⟩ hε
    exact ⟨c, hc, hxc⟩
  have h3 := HenselianValuations.henselizationGeneratedByHenselRoot_of_isAdmissibleBase hw hb
  set T : Fin n → GaussPointFamily gr.Eb E (normAbsoluteValue K) N := fun t => gaussPointFamily E hE hKE hd hG (FF t) with hT
  have hKfin := trdeg_finite (K := K)
  obtain ⟨nK, hnK⟩ : ∃ nK : ℕ, Algebra.trdeg gr.Eb K ≤ nK := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hKfin
    exact ⟨m, hm.le⟩
  have hextE : ∀ σ : E →ₐ[gr.Eb] RealHahnSeriesField κ, (∀ z, ‖σ z‖ = ‖(z : RealHahnSeriesField κ)‖) →
      ∃ j : RealHahnSeriesField κ ≃ₐ[gr.Eb] RealHahnSeriesField κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z :=
    hBig.ext E (trdeg_henselization_finite E hE hKE)
  have htrK : ∀ Q ∈ pointsOverValuation gr.Eb κ (normAbsoluteValue K), ∃ g : isometries gr.Eb (RealHahnSeriesField κ), ∀ f : K, (g : RealHahnSeriesField κ ≃ₐ[gr.Eb] RealHahnSeriesField κ) f = Q f :=
    fun Q hQ => by
      obtain ⟨j, hj1, hj2⟩ := hBig.ext K hKfin Q (fun z => hQ z)
      exact ⟨⟨j, hj1⟩, hj2⟩
  obtain ⟨S, hs1, hs2, hs3, hs4, hs5, hNil⟩ :=
    hExistsConcreteSystem kk gr.Eb K κ p hTw inferInstance nK hnK hinf (normAbsoluteValue K) (Fin n) N (fun _ => E) T
  have hC : IsAttachedSystem T S := ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hTA : ∀ t {b a' Q Q'}, (T t).IsMove b a' Q Q' → (FF t).IsTranslate b a' Q Q' :=
    fun t _ _ _ _ h => isTranslate_of_gaussPointFamily_isMove E hE hKE hd hG hextE h
  have hAT : ∀ t {b a' Q Q'}, (FF t).IsTranslate b a' Q Q' → (T t).IsMove b a' Q Q' :=
    fun t _ _ _ _ h => gaussPointFamily_isMove_of_isTranslate E hE hKE hd hG h
  have hGrpS : ∀ t, S.HasComposableMoves t := fun t => hasComposableMoves_of_hasGroupLaw hC t (FF t) (hGrp t) (hTA t) htrK
  have hact : ∀ {b a' Q Q'}, Q ∈ pointsOverValuation gr.Eb κ (normAbsoluteValue K) → (T t₀).IsMove b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun hQ h => sd.act_eq _ _ _ _ (preservesValuation_of_mem_pointsOverValuation hQ) (hTA t₀ h)
  have hgrT := isGradedTrivialFamily_of_preservesGradedClass hC t₀ j₀ sd.ℓ sd.ℓi hact sd.gr
  obtain ⟨R⟩ := nonemptyRhoOfAdditiveNotNull kk κ _ _ _ (Fin n) N nK S hinf t₀ j₀ hgrT
    (move_move_eq_of_add hC t₀ j₀ sd.ℓ sd.ℓi hact sd.add) (exists_move_ne_of_not_isClose hC t₀ j₀ sd.ℓ sd.ℓi hact hG sd.ne)
  have hHens : ∀ t, (T t).HasHenselianShape := fun t => gaussPointFamily_shape_of_algClosed E hE hKE hd hG (FF t) h3
  have hgri : PreservesGradedClass sd.ℓi := preservesGradedClass_of_areInverseLetters sd.gr sd.inv
  have hvv : ∀ f, normAbsoluteValue K f = restrictValuation (normValuation (RealHahnSeriesField κ)) K f := fun f => rfl
  have hr : ∃ r : K, r ≠ 0 ∧ restrictValuation (normValuation (RealHahnSeriesField κ)) K r < 1 := by
    obtain ⟨x, hx0, hx1⟩ := hValFieldFinite.2.2
    have hx : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  haveI : Nonempty (PointClass gr.Eb κ (normAbsoluteValue K)) := ⟨pointClass K.val val_mem_pointsOverValuation⟩
  obtain ⟨M, sh, u, h, hExt, e, α, Θb, hX, he1, hα, hΘ, hadd, hne, hcomm, hψ⟩ :=
    hExistsOneParameterWordFlow kk κ _ _ _ (Fin n) p N nK S hinf hGrpS hNil t₀ j₀ R
      (fun M sh u h => WordSpecializationIsLetter (restrictValuation (normValuation (RealHahnSeriesField κ)) K) T t₀ S M u h)
      (fun M sh hBal hgen => hSp kk gr.Eb K κ hTw hinf (normAbsoluteValue K) (restrictValuation (normValuation (RealHahnSeriesField κ)) K) hvv hr (Fin n) N nK
        (fun _ => E) T S hC hHens t₀ j₀ R sd.ℓ sd.ℓi sd.gr hgri
        (fun b a' Q Q' hQ hm => hact hQ hm) M sh hBal hgen)
  choose ℓ ℓi hgl hgli hinvl hstep hsemi using fun j => hX (α j) (fun y₀ => hα y₀ j)
  obtain ⟨hEL, hcompL⟩ := hL gr.Eb K κ (restrictValuation (normValuation (RealHahnSeriesField κ)) K)
  obtain ⟨Θ, Θi, hgΘ, hgΘi, hinvΘ, hfoldΘ⟩ := hcompL e ℓ ℓi fun i => ⟨hgl i, hgli i, hinvl i⟩
  have hfold : ∀ P s, IsIsometricPoint (restrictValuation (normValuation (RealHahnSeriesField κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P :=
    fun P s hP hs => (hfoldΘ P s hP hs).1
  refine ⟨e, Θ, Θi, he1, hgΘ, hgΘi, hinvΘ, fun g hg P s hP hs =>
    ⟨(hEL e Θ).1 g hg P s (isIsometricPoint_of_mem_pointsOverValuation (mem_pointsOverValuation_of_preservesValuation hP)) hs,
      (hEL e Θi).1 g hg P s (isIsometricPoint_of_mem_pointsOverValuation (mem_pointsOverValuation_of_preservesValuation hP)) hs⟩,
    fun P Q s s' hP hn hs hs' => ⟨isClose_act_of_lipschitz Θ (hEL e Θ).2 (mem_pointsOverValuation_of_preservesValuation hP) hn hs hs',
      isClose_act_of_lipschitz Θi (hEL e Θi).2 (mem_pointsOverValuation_of_preservesValuation hP) hn hs hs'⟩,
    fun P s c hP hs hc => isClose_act_act_add hExt α hα Θb hΘ ℓ hstep Θ hfold hadd (mem_pointsOverValuation_of_preservesValuation hP) s c hs hc,
    fun P hP => exists_not_isClose_act hExt α hα Θb hΘ ℓ hstep Θ hfold hne (mem_pointsOverValuation_of_preservesValuation hP),
    fun t hgt Q a' s Q₁ Q₂ hQ hs h1 h2 => isClose_act_isMove_of_commute hExt α hα Θb hΘ ℓ hstep Θ hfold hC t
      (isGradedTrivialFamily_of_actsTriviallyOnGraded hC t (FF t) hgt (hTA t)) hcomm (mem_pointsOverValuation_of_preservesValuation hQ) hs (hAT t h1) (hAT t h2),
    fun f hsm hfix P s hP hs => ?_, ?_⟩
  · have hχ : ∀ t, ∃ χ : (Fin N → RealHahnSeriesField κ) → RealHahnSeriesField κ, ∀ Q ∈ pointsOverValuation gr.Eb κ (normAbsoluteValue K), ∀ a' Q',
        (T t).IsMove true a' Q Q' → Q' f = Q f * χ a' :=
      fun t => exists_move_apply_eq_mul_of_isSemiInvariant E hE hKE hd hG (FF t) (hsm t)
    have hΦ : (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f := Subtype.ext hfix
    refine ⟨?_, ?_⟩
    · rw [hfold P s (isIsometricPoint_of_mem_pointsOverValuation (mem_pointsOverValuation_of_preservesValuation hP)) hs]
      exact apply_foldr_act_eq_of_act_apply_eq ℓ s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').1) _
        (mem_pointsOverValuation_of_preservesValuation hP)
    · rw [(hfoldΘ P s (isIsometricPoint_of_mem_pointsOverValuation (mem_pointsOverValuation_of_preservesValuation hP)) hs).2]
      exact apply_foldl_act_eq_of_act_apply_eq ℓi s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').2) _
        (mem_pointsOverValuation_of_preservesValuation hP)
  · have hLeg : S.IsLegal (pointClass K.val val_mem_pointsOverValuation) (fun j => (a j).coeff 0) := by
      unfold MoveSystem.IsLegal; rw [residueField_grade_pointClass hC]; exact CoeffsInBaseField.algebraicIndependent_of_isGaussPoint (isGaussPoint_of_isGaussTuple hG)
    choose ψb Dv a₁ a₂ Cg hCoef hu1 hu2 hdeg hlead hconn hzC hcC using
      fun t => hψ t (pointClass K.val val_mem_pointsOverValuation) _ hLeg
    refine ⟨Finset.univ.sup fun t => Finset.univ.sup (Dv t), fun t => ?_⟩
    have hD : ∀ l, Dv t l ≤ Finset.univ.sup fun t => Finset.univ.sup (Dv t) := fun l =>
      (Finset.le_sup (f := Dv t) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (Dv t)) (Finset.mem_univ t))
    have hBRF : (S.L (S.xi (pointClass K.val val_mem_pointsOverValuation)) ⊔ adjoin kk (range fun j => (a j).coeff 0) :
        IntermediateField kk κ) ≤ residueIntermediateField K a :=
      sup_le (by rw [residueField_grade_pointClass hC]; exact residueIntermediateField_val_le a)
        (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact coeff_zero_mem_residueIntermediateField (isGaussPoint_of_isGaussTuple hG).1 i))
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_lift_evalCharacter_system p _ hBRF (ψb t) (Dv t) (a₁ t) (a₂ t)
      (hCoef t) (hu1 t) (hu2 t) (hdeg t) (hlead t) _ hD
    refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, fun z hz hlt Q₁ Q₂ h1 h2 => ?_⟩
    have hmem := (hzC t _).1 (hψ5 z hz hlt)
    have hcm := hcC t _ (pointClass K.val val_mem_pointsOverValuation) hmem rfl
    exact isClose_act_isMove_of_move_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hC t val_mem_pointsOverValuation
      (s := fun j => z (Sum.inl j)) (s' := fun j => z (Sum.inr j)) (fun j => hz _) (fun j => hz _)
      hcm (hAT t h1) (hAT t h2)

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
