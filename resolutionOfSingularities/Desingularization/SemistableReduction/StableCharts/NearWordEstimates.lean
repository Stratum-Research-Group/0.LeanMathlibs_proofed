import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ThetaExtraLetterCommutation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem exists_norm_evalWord_nearWords_sub_le [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hp : 2 ≤ p) (hB : LargeField k Ω) (hK : Algebra.EssFiniteType k K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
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
        simp only [letters_thetaLetterIndex, nearPairSForm, nearPairCForm, sum_coordinateForm_mul, sum_coordinateForm_add_mul, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_twice_sub_add_le Lt hG TH hs hc
      · intro z' hz
        simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
        have hpsi : ∀ l, evalAdditiveSystem p (TH.ψ t l) id s z' = 0 := fun l => by
          rw [← pow_add_eval₂_familyLowerTerms TH t l s c z']; exact hz l
        have hz1 := norm_le_one_of_pow_add_eval₂_familyLowerTerms_eq_zero hp TH t hs hz
        simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
        simp only [letters_thetaLetterIndex, letters_familyLetterIndex, nearPairSForm, thirdBlockCoordinateForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_familyLetter_comm_le Lt hB hK hG TH t hs hz1 hpsi _ _
    · intro z' hz
      simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
      have hpsi : ∀ l, evalAdditiveSystem p (TH.ψ t l) id s z' = 0 := fun l => by
        rw [← pow_add_eval₂_familyLowerTerms TH t l s c z']; exact hz l
      have hz1 := norm_le_one_of_pow_add_eval₂_familyLowerTerms_eq_zero hp TH t hs hz
      simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
      rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil, evalWord_nil]
      simp only [letters_thetaLetterIndex, letters_familyLetterIndex, nearPairSForm, thirdBlockCoordinateForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]
      obtain ⟨θ, hθ, h⟩ := exists_norm_thetaLetter_familyLetter_commutator_sub_le Lt hB hK hG TH t hs hz1 hpsi _ _
      exact ⟨θ, hθ, fun f => h f⟩
  · intro z' hz
    simp only [nearWordsLeft, nearWordsRight, Fin.append_right]
    rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
    simp only [letters_thetaLetterIndex, letters_extraLetterIndex, nearPairSForm, nearPairCForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]
    exact exists_norm_thetaLetter_extraLetter_comm_le Lt hB hK hG TH hℓ l hs hc hL1 hL2 hc0

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
