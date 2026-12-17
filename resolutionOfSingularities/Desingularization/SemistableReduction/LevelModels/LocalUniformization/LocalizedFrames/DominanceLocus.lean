import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedTubeSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A : LocalizedFrame vk}

abbrev StableRationalIdeal (A : LocalizedFrame vk) : Type u := {p : IdealSheaf vk A.K × ℕ // A.IsStableIdeal p.1 ∧ 0 < p.2}
abbrev StableModel (A : LocalizedFrame vk) : Type u := {J : IdealSheaf vk A.K // A.IsStableIdeal J}
noncomputable def logNorm (J : StableRationalIdeal A) (w : NormalizedTubeSpace A) : ℝ := Real.log (A.idealNorm J.1.1 w.1) / J.1.2
def dominanceLocus (s : StableModel A) (J : StableRationalIdeal A) : Set (NormalizedTubeSpace A) := {w | A.BoundsIdealAt s.1 J.1.1 w.1}

theorem stableRationalIdeal_isAdmissibleIdeal (J : StableRationalIdeal A) : A.F.IsAdmissibleIdeal A.variety J.1.1 := J.2.1.1
theorem stableModel_isAdmissibleIdeal (s : StableModel A) : A.F.IsAdmissibleIdeal A.variety s.1 := s.2.1
theorem stableRationalIdeal_exponent_pos (J : StableRationalIdeal A) : (0 : ℝ) < J.1.2 := Nat.cast_pos.2 J.2.2

theorem isStableIdeal_idealPow (C : LogTaylorCalculus vk) {a : IdealSheaf vk A.K} (h : A.IsStableIdeal a) (n : ℕ) : A.IsStableIdeal (idealPow a n) :=
  ((C.see.st A).2.2 a a h h).2.2 n
theorem isStableIdeal_idealMul (C : LogTaylorCalculus vk) {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) : A.IsStableIdeal (idealMul a b) :=
  ((C.see.st A).2.2 a b ha hb).1
theorem isStableIdeal_idealAdd (C : LogTaylorCalculus vk) {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) : A.IsStableIdeal (idealAdd a b) :=
  ((C.see.st A).2.2 a b ha hb).2.1

def rationalIdealOne (C : LogTaylorCalculus vk) : StableRationalIdeal A := ⟨(A.unitIdeal, 1), (C.see.st A).1, one_pos⟩
def boundaryRationalIdeal (C : LogTaylorCalculus vk) : StableRationalIdeal A := ⟨(A.F.π, 1), (C.see.st A).2.1, one_pos⟩
def rationalIdealMul (C : LogTaylorCalculus vk) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(idealMul (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2), a.1.2 * b.1.2),
    isStableIdeal_idealMul C (isStableIdeal_idealPow C a.2.1 _) (isStableIdeal_idealPow C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealSup (C : LogTaylorCalculus vk) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(idealAdd (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2), a.1.2 * b.1.2),
    isStableIdeal_idealAdd C (isStableIdeal_idealPow C a.2.1 _) (isStableIdeal_idealPow C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealPow (C : LogTaylorCalculus vk) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : StableRationalIdeal A :=
  ⟨(idealPow a.1.1 q.1.num.toNat, a.1.2 * q.1.den), isStableIdeal_idealPow C a.2.1 _, Nat.mul_pos a.2.2 q.1.den_pos⟩
def toRationalIdeal (s : StableModel A) : StableRationalIdeal A := ⟨(s.1, 1), s.2, one_pos⟩
def trivialModel (C : LogTaylorCalculus vk) : StableModel A := ⟨A.unitIdeal, (C.see.st A).1⟩

section
variable (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk)
include L C

theorem logNorm_nonpos (J : StableRationalIdeal A) (w : NormalizedTubeSpace A) : logNorm J w ≤ 0 :=
  div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (idealNorm_pos L (stableRationalIdeal_isAdmissibleIdeal J) w.2.1).le (idealNorm_le_one L (stableRationalIdeal_isAdmissibleIdeal J).1 w.2.1),
    Nat.cast_nonneg _⟩)

theorem logNorm_rationalIdealOne (w : NormalizedTubeSpace A) : logNorm (rationalIdealOne C) w = 0 := by
  show Real.log (A.idealNorm A.unitIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [idealNorm_unitIdeal L w.2.1 (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)).1]; simp

theorem logNorm_boundaryRationalIdeal (w : NormalizedTubeSpace A) : logNorm (boundaryRationalIdeal C) w = -1 := by
  show Real.log (A.idealNorm A.F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [show A.idealNorm A.F.π w.1 = Real.exp (-1) from w.2.2, Real.log_exp]; simp

theorem logNorm_rationalIdealMul (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) : logNorm (rationalIdealMul C a b) w = logNorm a w + logNorm b w := by
  have ha := stableRationalIdeal_isAdmissibleIdeal a; have hb := stableRationalIdeal_isAdmissibleIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (idealMul (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    Real.log (A.idealNorm a.1.1 w.1) / a.1.2 + Real.log (A.idealNorm b.1.1 w.1) / b.1.2
  rw [idealNorm_idealMul L (isStableIdeal_idealPow C a.2.1 _).1.1 (isStableIdeal_idealPow C b.2.1 _).1.1 w.2.1, idealNorm_idealPow L ha.1 w.2.1, idealNorm_idealPow L hb.1 w.2.1,
    Real.log_mul (pow_pos pa _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem logNorm_rationalIdealSup (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) : logNorm (rationalIdealSup C a b) w = max (logNorm a w) (logNorm b w) := by
  have ha := stableRationalIdeal_isAdmissibleIdeal a; have hb := stableRationalIdeal_isAdmissibleIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (idealAdd (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    max (Real.log (A.idealNorm a.1.1 w.1) / a.1.2) (Real.log (A.idealNorm b.1.1 w.1) / b.1.2)
  rw [idealNorm_idealAdd L (isStableIdeal_idealPow C a.2.1 _).1.1 (isStableIdeal_idealPow C b.2.1 _).1.1 w.2.1, idealNorm_idealPow L ha.1 w.2.1, idealNorm_idealPow L hb.1 w.2.1]
  have e1 : Real.log (A.idealNorm a.1.1 w.1) / a.1.2 =
      Real.log (A.idealNorm a.1.1 w.1 ^ b.1.2) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
    rw [Real.log_pow]; push_cast; field_simp
  have e2 : Real.log (A.idealNorm b.1.1 w.1) / b.1.2 =
      Real.log (A.idealNorm b.1.1 w.1 ^ a.1.2) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
    rw [Real.log_pow]; push_cast; field_simp
  rw [e1, e2, max_div_div_right (Nat.cast_nonneg _)]
  congr 1
  rcases le_total (A.idealNorm a.1.1 w.1 ^ b.1.2) (A.idealNorm b.1.1 w.1 ^ a.1.2) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log (pow_pos pa _) h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (pow_pos pb _) h)]

theorem logNorm_rationalIdealPow (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) (w : NormalizedTubeSpace A) : logNorm (rationalIdealPow C a q) w = (q.1 : ℝ) * logNorm a w := by
  have ha := stableRationalIdeal_isAdmissibleIdeal a
  have na := stableRationalIdeal_exponent_pos a
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  show Real.log (A.idealNorm (idealPow a.1.1 q.1.num.toNat) w.1) / ((a.1.2 * q.1.den : ℕ) : ℝ) =
    (q.1 : ℝ) * (Real.log (A.idealNorm a.1.1 w.1) / a.1.2)
  rw [idealNorm_idealPow L ha.1 w.2.1, Real.log_pow]
  have e : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  have hd : (0 : ℝ) < q.1.den := Nat.cast_pos.2 q.1.den_pos
  rw [e, Rat.cast_def]
  push_cast
  field_simp

theorem hasLogCoordinatesAtCenter_of_mem_dominanceLocus {s : StableModel A} {a : StableRationalIdeal A} {w : NormalizedTubeSpace A} (h : w ∈ dominanceLocus s a) : HasLogCoordinatesAtCenter A.F s.1 w.1 :=
  (C.see.ops A s.1 a.1.1 a.1.1 (stableModel_isAdmissibleIdeal s) (stableRationalIdeal_isAdmissibleIdeal a) (stableRationalIdeal_isAdmissibleIdeal a) w.1 w.2.1).2.2.2.2.1 h

theorem boundsIdealAt_idealPow_iff {s : StableModel A} {a : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) {n : ℕ} (hn : 0 < n) {w : NormalizedTubeSpace A} :
    A.BoundsIdealAt s.1 (idealPow a n) w.1 ↔ A.BoundsIdealAt s.1 a w.1 :=
  (C.see.ops A s.1 a a (stableModel_isAdmissibleIdeal s) ha.1 ha.1 w.1 w.2.1).2.2.1 n hn

theorem dominanceLocus_subset_one (s : StableModel A) (J : StableRationalIdeal A) : dominanceLocus s J ⊆ dominanceLocus s (rationalIdealOne C) := fun w h =>
  (C.see.ops A s.1 A.unitIdeal A.unitIdeal (stableModel_isAdmissibleIdeal s) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.1.2 (hasLogCoordinatesAtCenter_of_mem_dominanceLocus L C h)

theorem hasLogCoordinatesAtCenter_of_mem_dominanceLocus_one {s : StableModel A} {w : NormalizedTubeSpace A} (h : w ∈ dominanceLocus s (rationalIdealOne C)) : HasLogCoordinatesAtCenter A.F s.1 w.1 := hasLogCoordinatesAtCenter_of_mem_dominanceLocus L C h

theorem dominanceLocus_one_subset_toRationalIdeal (s : StableModel A) : dominanceLocus s (rationalIdealOne C) ⊆ dominanceLocus s (toRationalIdeal s) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (stableModel_isAdmissibleIdeal s) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (hasLogCoordinatesAtCenter_of_mem_dominanceLocus_one L C h)).1

theorem dominanceLocus_one_subset_boundaryRationalIdeal (s : StableModel A) : dominanceLocus s (rationalIdealOne C) ⊆ dominanceLocus s (boundaryRationalIdeal C) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (stableModel_isAdmissibleIdeal s) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) (stableRationalIdeal_isAdmissibleIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (hasLogCoordinatesAtCenter_of_mem_dominanceLocus_one L C h)).2

theorem dominanceLocus_trans (t s : StableModel A) (J : StableRationalIdeal A) : dominanceLocus t (toRationalIdeal s) ∩ dominanceLocus s J ⊆ dominanceLocus t J := fun w h =>
  C.see.trans A t.1 s.1 J.1.1 t.2 s.2 J.2.1 w.1 w.2.1 h.1 h.2

theorem dominanceLocus_rationalIdealMul (s : StableModel A) (a b : StableRationalIdeal A) : dominanceLocus s (rationalIdealMul C a b) = dominanceLocus s a ∩ dominanceLocus s b := by
  ext w
  show A.BoundsIdealAt s.1 (idealMul (idealPow a.1.1 b.1.2) (idealPow b.1.1 a.1.2)) w.1 ↔ A.BoundsIdealAt s.1 a.1.1 w.1 ∧ A.BoundsIdealAt s.1 b.1.1 w.1
  rw [(C.see.ops A s.1 _ _ (stableModel_isAdmissibleIdeal s) (isStableIdeal_idealPow C a.2.1 _).1 (isStableIdeal_idealPow C b.2.1 _).1 w.1 w.2.1).1,
    boundsIdealAt_idealPow_iff L C a.2.1 b.2.2, boundsIdealAt_idealPow_iff L C b.2.1 a.2.2]

theorem inter_dominanceLocus_subset_rationalIdealSup (s : StableModel A) (a b : StableRationalIdeal A) : dominanceLocus s a ∩ dominanceLocus s b ⊆ dominanceLocus s (rationalIdealSup C a b) := fun w h =>
  (C.see.ops A s.1 _ _ (stableModel_isAdmissibleIdeal s) (isStableIdeal_idealPow C a.2.1 b.1.2).1 (isStableIdeal_idealPow C b.2.1 a.1.2).1 w.1 w.2.1).2.1
    ((boundsIdealAt_idealPow_iff L C a.2.1 b.2.2).2 h.1) ((boundsIdealAt_idealPow_iff L C b.2.1 a.2.2).2 h.2)

theorem dominanceLocus_rationalIdealPow (s : StableModel A) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : dominanceLocus s (rationalIdealPow C a q) = dominanceLocus s a := by
  ext w
  exact boundsIdealAt_idealPow_iff L C a.2.1 (Int.lt_toNat.2 (Rat.num_pos.2 q.2))

theorem mem_dominanceLocus_of_logNorm_eq_on_level_set (s : StableModel A) (a b J J' : StableRationalIdeal A) (w : NormalizedTubeSpace A) (ha : w ∈ dominanceLocus s a) (hb : w ∈ dominanceLocus s b)
    (h : ∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') (hJ : w ∈ dominanceLocus s J) :
    w ∈ dominanceLocus s J' := by
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (stableModel_isAdmissibleIdeal s) w.1 w.2 (hasLogCoordinatesAtCenter_of_mem_dominanceLocus L C ha)
  let η' : NormalizedTubeSpace A := ⟨η, hη⟩
  have la : logNorm a η' = logNorm a w := by
    show Real.log (A.idealNorm a.1.1 η) / _ = Real.log (A.idealNorm a.1.1 w.1) / _
    rw [(he a.1.1 (stableRationalIdeal_isAdmissibleIdeal a)).1 ha]
  have lb : logNorm b η' = logNorm b w := by
    show Real.log (A.idealNorm b.1.1 η) / _ = Real.log (A.idealNorm b.1.1 w.1) / _
    rw [(he b.1.1 (stableRationalIdeal_isAdmissibleIdeal b)).1 hb]
  have lJ : logNorm J η' = logNorm J w := by
    show Real.log (A.idealNorm J.1.1 η) / _ = Real.log (A.idealNorm J.1.1 w.1) / _
    rw [(he J.1.1 (stableRationalIdeal_isAdmissibleIdeal J)).1 hJ]
  have e1 := h η' (by rw [la, lb])
  have e2 := h w rfl
  have e3 : logNorm J' η' = logNorm J' w := by rw [← e1, ← e2, lJ]
  have e4 : Real.log (A.idealNorm J'.1.1 η) = Real.log (A.idealNorm J'.1.1 w.1) := by
    have := stableRationalIdeal_exponent_pos J'
    have e3' : Real.log (A.idealNorm J'.1.1 η) / J'.1.2 = Real.log (A.idealNorm J'.1.1 w.1) / J'.1.2 := e3
    field_simp at e3'
    exact e3'
  exact (he J'.1.1 (stableRationalIdeal_isAdmissibleIdeal J')).2 (idealNorm_eq_of_log_eq L (stableRationalIdeal_isAdmissibleIdeal J') (stableRationalIdeal_isAdmissibleIdeal J') hη.1 w.2.1 e4)

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
