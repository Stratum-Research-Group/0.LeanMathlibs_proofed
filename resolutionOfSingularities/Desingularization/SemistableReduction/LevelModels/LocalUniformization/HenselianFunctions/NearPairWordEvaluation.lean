import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerClosePoints
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [Field Ω] {X : Type*} {n nA e : ℕ} (m : Fin (numLetters n nA) → (Fin e → Ω) → X → X)
  (s c z' : Fin e → Ω) (Q : X)

theorem sum_coordForm_mul_eq_apply {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ j, ((coordForm e M f i j : ℤ) : Ω) * z j) = fun i => z (f i) := by
  funext i; simp [coordForm]

theorem evalWord_nearPairLeft_nearIndexAdd : evalWord m (nearPairLeft n nA e (nearIndexAdd n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaIndex n nA true) c (m (thetaIndex n nA true) s Q) := by
  simp [nearPairLeft, nearIndexAdd, evalWord, nearParamForm, nearOffsetForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right, append_addNat_eq_right]

theorem evalWord_nearPairRight_nearIndexAdd : evalWord m (nearPairRight n nA e (nearIndexAdd n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaIndex n nA true) (s + c) Q := by
  simp [nearPairRight, nearIndexAdd, evalWord, nearParamForm, nearOffsetForm, coordForm, Finset.sum_add_distrib, add_mul, Fin.append_left, Fin.append_right, append_addNat_eq_right]
  rfl

theorem evalWord_nearPairLeft_nearIndexCommute (t : Fin n) : evalWord m (nearPairLeft n nA e (nearIndexCommute n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaIndex n nA true) s (m (familyIndex n nA true t) (fun _ => 0) Q) := by
  simp [nearPairLeft, nearIndexCommute, evalWord, nearParamForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right]

theorem evalWord_nearPairRight_nearIndexCommute (t : Fin n) : evalWord m (nearPairRight n nA e (nearIndexCommute n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (familyIndex n nA true t) (fun _ => 0) (m (thetaIndex n nA true) z' Q) := by
  simp [nearPairRight, nearIndexCommute, evalWord, nearTargetForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right]

theorem evalWord_nearPairLeft_nearIndexCommutator (t : Fin n) : evalWord m (nearPairLeft n nA e (nearIndexCommutator n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaIndex n nA false) z' (m (familyIndex n nA false t) (fun _ => 0) (m (thetaIndex n nA true) s (m (familyIndex n nA true t) (fun _ => 0) Q))) := by
  simp [nearPairLeft, nearIndexCommutator, evalWord, nearParamForm, nearTargetForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right]

theorem evalWord_nearPairRight_nearIndexCommutator (t : Fin n) : evalWord m (nearPairRight n nA e (nearIndexCommutator n nA t)) (Fin.append (Fin.append s c) z') Q = Q := by
  simp [nearPairRight, nearIndexCommutator, evalWord, Fin.append_left, Fin.append_right]

theorem evalWord_nearPairLeft_nearIndexLetter (l : Fin nA) : evalWord m (nearPairLeft n nA e (nearIndexLetter n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (thetaIndex n nA true) s (m (letterIndex n nA l) c Q) := by
  simp [nearPairLeft, nearIndexLetter, evalWord, nearParamForm, nearOffsetForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right, append_addNat_eq_right]

theorem evalWord_nearPairRight_nearIndexLetter (l : Fin nA) : evalWord m (nearPairRight n nA e (nearIndexLetter n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (letterIndex n nA l) c (m (thetaIndex n nA true) s Q) := by
  simp [nearPairRight, nearIndexLetter, evalWord, nearParamForm, nearOffsetForm, sum_coordForm_mul_eq_apply, Fin.append_left, Fin.append_right, append_addNat_eq_right]

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
