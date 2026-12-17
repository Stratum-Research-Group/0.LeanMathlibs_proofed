import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WordEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem evalWord_exactPairLeft_eq_exactPairRight (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) :
    ∀ r (P : adjoinParams K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairLeft n nA e r) z P =
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairRight n nA e r) z P := by
  intro r P z hP hz
  have hPi : IsIsometric P := fun x => norm_apply_of_isIsometricPoint hP x
  have hs : ∀ i : Fin e, ‖z (Fin.castAdd e i)‖ ≤ 1 := fun i => hz _
  show _ = P
  refine Fin.addCases (fun r' => ?_) (fun t => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · fin_cases r''
      · simp only [exactPairLeft, Fin.append_left, exactParamForm]
        change (letters Lt (thetaIndex n nA false)).act ((letters Lt (thetaIndex n nA true)).act P
          (fun i => ∑ m, ((coordForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((coordForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaIndex, letters_thetaIndex, sum_coordForm_mul]
        exact thetaAct_not_thetaAct Lt hG TH true hPi hs
      · simp only [exactPairLeft, Fin.append_left, exactParamForm]
        change (letters Lt (thetaIndex n nA true)).act ((letters Lt (thetaIndex n nA false)).act P
          (fun i => ∑ m, ((coordForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((coordForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaIndex, letters_thetaIndex, sum_coordForm_mul]
        exact thetaAct_not_thetaAct Lt hG TH false hPi hs
    · simp only [exactPairLeft, Fin.append_left, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyIndex]
      simpa using familyAct_not_familyAct Lt hB hK true t hPi _ _
  · simp only [exactPairLeft, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyIndex]
    simpa using familyAct_not_familyAct Lt hB hK false t hPi _ _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
