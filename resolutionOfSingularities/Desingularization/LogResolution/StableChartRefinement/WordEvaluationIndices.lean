import Desingularization.LogResolution.StableChartRefinement.ClosenessOnLevels
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [Field Ω] {X : Type*} {n nA e : ℕ} (m : Fin (numLetters n nA) → (Fin e → Ω) → X → X)
  (s c z' : Fin e → Ω) (Q : X)

theorem sum_intCast_mul_eq_comp {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ j, ((paramForm e M f i j : ℤ) : Ω) * z j) = fun i => z (f i) := by
  funext i; simp [paramForm]

theorem evalWord_lhs_addIndex : evalWord m (nearWordsLeft n nA e (thetaPairIndex n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsLeft, thetaPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_rhs_addIndex : evalWord m (nearWordsRight n nA e (thetaPairIndex n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) (s + c) Q := by
  simp [nearWordsRight, thetaPairIndex, evalWord, nearPairForm, secondParamForm, paramForm, Finset.sum_add_distrib, add_mul, Fin.append_left, Fin.append_right, append_addNat]
  rfl

theorem evalWord_lhs_familyPairIndex (t : Fin n) : evalWord m (nearWordsLeft n nA e (familyPairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (phiLetterIndex n nA true t) (fun _ => 0) Q) := by
  simp [nearWordsLeft, familyPairIndex, evalWord, nearPairForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_rhs_familyPairIndex (t : Fin n) : evalWord m (nearWordsRight n nA e (familyPairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (phiLetterIndex n nA true t) (fun _ => 0) (m (thetaLetterIndex n nA true) z' Q) := by
  simp [nearWordsRight, familyPairIndex, evalWord, paramFormLastBlock, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_lhs_familyInversePairIndex (t : Fin n) : evalWord m (nearWordsLeft n nA e (familyInversePairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA false) z' (m (phiLetterIndex n nA false t) (fun _ => 0) (m (thetaLetterIndex n nA true) s (m (phiLetterIndex n nA true t) (fun _ => 0) Q))) := by
  simp [nearWordsLeft, familyInversePairIndex, evalWord, nearPairForm, paramFormLastBlock, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_rhs_familyInversePairIndex (t : Fin n) : evalWord m (nearWordsRight n nA e (familyInversePairIndex n nA t)) (Fin.append (Fin.append s c) z') Q = Q := by
  simp [nearWordsRight, familyInversePairIndex, evalWord, Fin.append_left, Fin.append_right]

theorem evalWord_lhs_commuteIndex (l : Fin nA) : evalWord m (nearWordsLeft n nA e (letterPairIndex n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (letterIndex n nA l) c Q) := by
  simp [nearWordsLeft, letterPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_rhs_commuteIndex (l : Fin nA) : evalWord m (nearWordsRight n nA e (letterPairIndex n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (letterIndex n nA l) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsRight, letterPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

end
end Desingularization.LogResolution.PushedBall.ChartPointTower
