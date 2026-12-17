import Desingularization.SemistableReduction.StableCharts.WordEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem evalWord_exactWordsLeft_eq_right (hB : LargeField k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) :
    ∀ r (P : adjoinTuple K a →ₐ[k] Ω) z, IsPointOverValuation (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsLeft n nA e r) z P =
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsRight n nA e r) z P := by
  intro r P z hP hz
  have hPi : IsIsometric P := fun x => norm_apply_of_isPointOverValuation hP x
  have hs : ∀ i : Fin e, ‖z (Fin.castAdd e i)‖ ≤ 1 := fun i => hz _
  show _ = P
  refine Fin.addCases (fun r' => ?_) (fun t => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · fin_cases r''
      · simp only [exactWordsLeft, Fin.append_left, exactPairForm]
        change (letters Lt (thetaLetterIndex n nA false)).act ((letters Lt (thetaLetterIndex n nA true)).act P
          (fun i => ∑ m, ((coordinateForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((coordinateForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaLetterIndex, letters_thetaLetterIndex, sum_coordinateForm_mul]
        exact thetaLetter_act_not_act Lt hG TH true hPi hs
      · simp only [exactWordsLeft, Fin.append_left, exactPairForm]
        change (letters Lt (thetaLetterIndex n nA true)).act ((letters Lt (thetaLetterIndex n nA false)).act P
          (fun i => ∑ m, ((coordinateForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((coordinateForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaLetterIndex, letters_thetaLetterIndex, sum_coordinateForm_mul]
        exact thetaLetter_act_not_act Lt hG TH false hPi hs
    · simp only [exactWordsLeft, Fin.append_left, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyLetterIndex]
      simpa using familyLetter_act_not_act Lt hB hK true t hPi _ _
  · simp only [exactWordsLeft, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyLetterIndex]
    simpa using familyLetter_act_not_act Lt hB hK false t hPi _ _

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
