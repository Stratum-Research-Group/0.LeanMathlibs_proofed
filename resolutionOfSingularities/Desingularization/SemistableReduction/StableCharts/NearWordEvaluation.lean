import Desingularization.SemistableReduction.StableCharts.Closeness
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [Field Ω] {X : Type*} {n nA e : ℕ} (m : Fin (numLetters n nA) → (Fin e → Ω) → X → X)
  (s c z' : Fin e → Ω) (Q : X)

theorem sum_coordinateForm_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ j, ((coordinateForm e M f i j : ℤ) : Ω) * z j) = fun i => z (f i) := by
  funext i; simp [coordinateForm]

theorem evalWord_nearWordsLeft_nearIndexThetaAdd : evalWord m (nearWordsLeft n nA e (nearIndexThetaAdd n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsLeft, nearIndexThetaAdd, evalWord, nearPairSForm, nearPairCForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_nearWordsRight_nearIndexThetaAdd : evalWord m (nearWordsRight n nA e (nearIndexThetaAdd n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) (s + c) Q := by
  simp [nearWordsRight, nearIndexThetaAdd, evalWord, nearPairSForm, nearPairCForm, coordinateForm, Finset.sum_add_distrib, add_mul, Fin.append_left, Fin.append_right, append_addNat]
  rfl

theorem evalWord_nearWordsLeft_nearIndexFamilySwap (t : Fin n) : evalWord m (nearWordsLeft n nA e (nearIndexFamilySwap n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (familyLetterIndex n nA true t) (fun _ => 0) Q) := by
  simp [nearWordsLeft, nearIndexFamilySwap, evalWord, nearPairSForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]

theorem evalWord_nearWordsRight_nearIndexFamilySwap (t : Fin n) : evalWord m (nearWordsRight n nA e (nearIndexFamilySwap n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (familyLetterIndex n nA true t) (fun _ => 0) (m (thetaLetterIndex n nA true) z' Q) := by
  simp [nearWordsRight, nearIndexFamilySwap, evalWord, thirdBlockCoordinateForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]

theorem evalWord_nearWordsLeft_nearIndexFamilyCommutator (t : Fin n) : evalWord m (nearWordsLeft n nA e (nearIndexFamilyCommutator n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA false) z' (m (familyLetterIndex n nA false t) (fun _ => 0) (m (thetaLetterIndex n nA true) s (m (familyLetterIndex n nA true t) (fun _ => 0) Q))) := by
  simp [nearWordsLeft, nearIndexFamilyCommutator, evalWord, nearPairSForm, thirdBlockCoordinateForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right]

theorem evalWord_nearWordsRight_nearIndexFamilyCommutator (t : Fin n) : evalWord m (nearWordsRight n nA e (nearIndexFamilyCommutator n nA t)) (Fin.append (Fin.append s c) z') Q = Q := by
  simp [nearWordsRight, nearIndexFamilyCommutator, evalWord, Fin.append_left, Fin.append_right]

theorem evalWord_nearWordsLeft_nearIndexExtraLetter (l : Fin nA) : evalWord m (nearWordsLeft n nA e (nearIndexExtraLetter n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (extraLetterIndex n nA l) c Q) := by
  simp [nearWordsLeft, nearIndexExtraLetter, evalWord, nearPairSForm, nearPairCForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_nearWordsRight_nearIndexExtraLetter (l : Fin nA) : evalWord m (nearWordsRight n nA e (nearIndexExtraLetter n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (extraLetterIndex n nA l) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsRight, nearIndexExtraLetter, evalWord, nearPairSForm, nearPairCForm, sum_coordinateForm_mul, Fin.append_left, Fin.append_right, append_addNat]

end
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
