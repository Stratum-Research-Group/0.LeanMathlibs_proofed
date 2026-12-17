import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseExtendedLetterCommutation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem exists_close_evalWord_nearPair [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hp : 2 ≤ p) (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi)
    (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinParams K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinParams K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (evalPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (nearLowerTerms (nA := nA) TH r l) = 0) →
      ∃ θ : ℝ, θ < 1 ∧ ∀ f,
        ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairLeft n nA e r) (Fin.append (Fin.append s c) z') (adjoinParams K a).val f -
          evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairRight n nA e r) (Fin.append (Fin.append s c) z') (adjoinParams K a).val f‖
          ≤ θ * ‖(f : Ω)‖ := by
  intro r
  refine Fin.addCases (fun r' => ?_) (fun l => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · refine Fin.addCases (fun r₃ => ?_) (fun t => ?_) r''
      · intro z' hz
        simp only [nearPairLeft, nearPairRight, Fin.append_left, Matrix.cons_val_fin_one]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, nearParamForm, nearOffsetForm, sum_coordForm_mul, sum_coordForm_add_mul, Fin.append_left, Fin.append_right]
        exact exists_close_thetaLetter_act_act_add Lt hG TH hs hc
      · intro z' hz
        simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
        have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
          rw [← pow_add_eval₂_psiLowerTerms_eq_additiveSystemValue TH t l s c z']; exact hz l
        have hz1 := norm_le_one_of_pow_add_eval₂_psiLowerTerms_eq_zero hp TH t hs hz
        simp only [nearPairLeft, nearPairRight, Fin.append_left, Fin.append_right]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, letters_familyIndex, nearParamForm, nearTargetForm, sum_coordForm_mul, Fin.append_left, Fin.append_right]
        exact exists_close_thetaLetter_familyLetter_comm Lt hB hK hG TH t hs hz1 hpsi _ _
    · intro z' hz
      simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
      have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
        rw [← pow_add_eval₂_psiLowerTerms_eq_additiveSystemValue TH t l s c z']; exact hz l
      have hz1 := norm_le_one_of_pow_add_eval₂_psiLowerTerms_eq_zero hp TH t hs hz
      simp only [nearPairLeft, nearPairRight, Fin.append_left, Fin.append_right]
      rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil, evalWord_nil]
      simp only [letters_thetaIndex, letters_familyIndex, nearParamForm, nearTargetForm, sum_coordForm_mul, Fin.append_left, Fin.append_right]
      obtain ⟨θ, hθ, h⟩ := exists_close_commutator_thetaLetter_familyLetter Lt hB hK hG TH t hs hz1 hpsi _ _
      exact ⟨θ, hθ, fun f => h f⟩
  · intro z' hz
    simp only [nearPairLeft, nearPairRight, Fin.append_right]
    rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
    simp only [letters_thetaIndex, letters_letterIndex, nearParamForm, nearOffsetForm, sum_coordForm_mul, Fin.append_left, Fin.append_right]
    exact exists_close_thetaLetter_extendedLetter_comm Lt hB hK hG TH hℓ l hs hc hL1 hL2 hc0

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
