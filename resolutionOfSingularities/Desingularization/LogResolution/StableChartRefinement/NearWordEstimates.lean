import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ThetaExtraLetterCommutation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem exists_norm_evalWord_nearWords_sub_le [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hp : 2 ≤ p) (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
    (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinTuple K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (nearLowerTerms (nA := nA) TH r l) = 0) →
      ∃ θ : ℝ, θ < 1 ∧ ∀ f,
        ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e r) (Fin.append (Fin.append s c) z') (adjoinTuple K a).val f -
          evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e r) (Fin.append (Fin.append s c) z') (adjoinTuple K a).val f‖
          ≤ θ * ‖(f : Ω)‖ := by
  intro r
  refine Fin.addCases (fun r' => ?_) (fun l => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · refine Fin.addCases (fun r₃ => ?_) (fun t => ?_) r''
      · intro z' hz
        simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Matrix.cons_val_fin_one]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, nearPairForm, secondParamForm, sum_coeff_mul_eq_comp, sum_coeff_add_mul_eq_add, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_act_act_sub_add_le Lt hG TH hs hc
      · intro z' hz
        simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
        have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
          rw [← pow_add_eval₂_lowerTerms_eq_psiVal TH t l s c z']; exact hz l
        have hz1 := norm_le_one_of_familyLowerTerms_eq_zero hp TH t hs hz
        simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, letters_familyIndex, nearPairForm, paramFormLastBlock, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_familyLetter_comm_sub_le Lt hB hK hG TH t hs hz1 hpsi _ _
    · intro z' hz
      simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
      have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
        rw [← pow_add_eval₂_lowerTerms_eq_psiVal TH t l s c z']; exact hz l
      have hz1 := norm_le_one_of_familyLowerTerms_eq_zero hp TH t hs hz
      simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
      rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil, evalWord_nil]
      simp only [letters_thetaIndex, letters_familyIndex, nearPairForm, paramFormLastBlock, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
      obtain ⟨θ, hθ, h⟩ := exists_norm_thetaLetter_familyLetter_commutator_sub_le Lt hB hK hG TH t hs hz1 hpsi _ _
      exact ⟨θ, hθ, fun f => h f⟩
  · intro z' hz
    simp only [nearWordsLeft, nearWordsRight, Fin.append_right]
    rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
    simp only [letters_thetaIndex, letters_letterIndex, nearPairForm, secondParamForm, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
    exact exists_norm_thetaLetter_extraLetter_comm_sub_le Lt hB hK hG TH hℓ l hs hc hL1 hL2 hc0

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
