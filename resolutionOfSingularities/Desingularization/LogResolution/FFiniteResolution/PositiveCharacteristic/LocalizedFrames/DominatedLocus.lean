import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A : LocalizedFrame k}

abbrev StableRationalIdeal (A : LocalizedFrame k) : Type u := {p : IdealSheaf k A.K × ℕ // A.IsStable p.1 ∧ 0 < p.2}
abbrev StableIdeal (A : LocalizedFrame k) : Type u := {J : IdealSheaf k A.K // A.IsStable J}
noncomputable def logNorm (J : StableRationalIdeal A) (w : NormalizedTube A) : ℝ := Real.log (A.idealNorm J.1.1 w.1) / J.1.2
def dominatedLocus (s : StableIdeal A) (J : StableRationalIdeal A) : Set (NormalizedTube A) := {w | A.IsDominatedAt s.1 J.1.1 w.1}

theorem isAdmissibleIdeal_stableRationalIdeal (J : StableRationalIdeal A) : A.F.IsAdmissibleIdeal A.space J.1.1 := J.2.1.1
theorem isAdmissibleIdeal_stableIdeal (s : StableIdeal A) : A.F.IsAdmissibleIdeal A.space s.1 := s.2.1
theorem stableRationalIdeal_exponent_pos (J : StableRationalIdeal A) : (0 : ℝ) < J.1.2 := Nat.cast_pos.2 J.2.2

theorem isStable_powIdeal (C : OrderCalculus k) {a : IdealSheaf k A.K} (h : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 a a h h).2.2 n
theorem isStable_mulIdeal (C : OrderCalculus k) {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).1
theorem isStable_addIdeal (C : OrderCalculus k) {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (addIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).2.1

def rationalIdealOne (C : OrderCalculus k) : StableRationalIdeal A := ⟨(A.oneIdeal, 1), (C.see.st A).1, one_pos⟩
def rationalIdealBoundary (C : OrderCalculus k) : StableRationalIdeal A := ⟨(A.F.π, 1), (C.see.st A).2.1, one_pos⟩
def rationalIdealMul (C : OrderCalculus k) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_mulIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealSup (C : OrderCalculus k) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_addIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealPow (C : OrderCalculus k) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : StableRationalIdeal A :=
  ⟨(powIdeal a.1.1 q.1.num.toNat, a.1.2 * q.1.den), isStable_powIdeal C a.2.1 _, Nat.mul_pos a.2.2 q.1.den_pos⟩
def toRationalIdeal (s : StableIdeal A) : StableRationalIdeal A := ⟨(s.1, 1), s.2, one_pos⟩
def stableIdealOne (C : OrderCalculus k) : StableIdeal A := ⟨A.oneIdeal, (C.see.st A).1⟩

section
variable (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k)
include L C

theorem logNorm_nonpos (J : StableRationalIdeal A) (w : NormalizedTube A) : logNorm J w ≤ 0 :=
  div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (idealNorm_pos L (isAdmissibleIdeal_stableRationalIdeal J) w.2.1).le (idealNorm_le_one L (isAdmissibleIdeal_stableRationalIdeal J).1 w.2.1),
    Nat.cast_nonneg _⟩)

theorem logNorm_rationalIdealOne (w : NormalizedTube A) : logNorm (rationalIdealOne C) w = 0 := by
  show Real.log (A.idealNorm A.oneIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [idealNorm_oneIdeal L w.2.1 (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)).1]; simp

theorem logNorm_rationalIdealBoundary (w : NormalizedTube A) : logNorm (rationalIdealBoundary C) w = -1 := by
  show Real.log (A.idealNorm A.F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [show A.idealNorm A.F.π w.1 = Real.exp (-1) from w.2.2, Real.log_exp]; simp

theorem logNorm_rationalIdealMul (a b : StableRationalIdeal A) (w : NormalizedTube A) : logNorm (rationalIdealMul C a b) w = logNorm a w + logNorm b w := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a; have hb := isAdmissibleIdeal_stableRationalIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    Real.log (A.idealNorm a.1.1 w.1) / a.1.2 + Real.log (A.idealNorm b.1.1 w.1) / b.1.2
  rw [idealNorm_mulIdeal L (isStable_powIdeal C a.2.1 _).1.1 (isStable_powIdeal C b.2.1 _).1.1 w.2.1, idealNorm_powIdeal L ha.1 w.2.1, idealNorm_powIdeal L hb.1 w.2.1,
    Real.log_mul (pow_pos pa _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem logNorm_rationalIdealSup (a b : StableRationalIdeal A) (w : NormalizedTube A) : logNorm (rationalIdealSup C a b) w = max (logNorm a w) (logNorm b w) := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a; have hb := isAdmissibleIdeal_stableRationalIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    max (Real.log (A.idealNorm a.1.1 w.1) / a.1.2) (Real.log (A.idealNorm b.1.1 w.1) / b.1.2)
  rw [idealNorm_addIdeal L (isStable_powIdeal C a.2.1 _).1.1 (isStable_powIdeal C b.2.1 _).1.1 w.2.1, idealNorm_powIdeal L ha.1 w.2.1, idealNorm_powIdeal L hb.1 w.2.1]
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

theorem logNorm_rationalIdealPow (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) (w : NormalizedTube A) : logNorm (rationalIdealPow C a q) w = (q.1 : ℝ) * logNorm a w := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a
  have na := stableRationalIdeal_exponent_pos a
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  show Real.log (A.idealNorm (powIdeal a.1.1 q.1.num.toNat) w.1) / ((a.1.2 * q.1.den : ℕ) : ℝ) =
    (q.1 : ℝ) * (Real.log (A.idealNorm a.1.1 w.1) / a.1.2)
  rw [idealNorm_powIdeal L ha.1 w.2.1, Real.log_pow]
  have e : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  have hd : (0 : ℝ) < q.1.den := Nat.cast_pos.2 q.1.den_pos
  rw [e, Rat.cast_def]
  push_cast
  field_simp

theorem isLogRegularAtCenter_of_mem_dominatedLocus {s : StableIdeal A} {a : StableRationalIdeal A} {w : NormalizedTube A} (h : w ∈ dominatedLocus s a) : IsLogRegularAtCenter A.F s.1 w.1 :=
  (C.see.ops A s.1 a.1.1 a.1.1 (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal a) (isAdmissibleIdeal_stableRationalIdeal a) w.1 w.2.1).2.2.2.2.1 h

theorem isDominatedAt_powIdeal_iff {s : StableIdeal A} {a : IdealSheaf k A.K} (ha : A.IsStable a) {n : ℕ} (hn : 0 < n) {w : NormalizedTube A} :
    A.IsDominatedAt s.1 (powIdeal a n) w.1 ↔ A.IsDominatedAt s.1 a w.1 :=
  (C.see.ops A s.1 a a (isAdmissibleIdeal_stableIdeal s) ha.1 ha.1 w.1 w.2.1).2.2.1 n hn

theorem dominatedLocus_subset_one (s : StableIdeal A) (J : StableRationalIdeal A) : dominatedLocus s J ⊆ dominatedLocus s (rationalIdealOne C) := fun w h =>
  (C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.1.2 (isLogRegularAtCenter_of_mem_dominatedLocus L C h)

theorem isLogRegularAtCenter_of_mem_dominatedLocus_one {s : StableIdeal A} {w : NormalizedTube A} (h : w ∈ dominatedLocus s (rationalIdealOne C)) : IsLogRegularAtCenter A.F s.1 w.1 := isLogRegularAtCenter_of_mem_dominatedLocus L C h

theorem dominatedLocus_one_subset_toRationalIdeal (s : StableIdeal A) : dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (toRationalIdeal s) := fun w h =>
  ((C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (isLogRegularAtCenter_of_mem_dominatedLocus_one L C h)).1

theorem dominatedLocus_one_subset_boundary (s : StableIdeal A) : dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (rationalIdealBoundary C) := fun w h =>
  ((C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (isLogRegularAtCenter_of_mem_dominatedLocus_one L C h)).2

theorem dominatedLocus_trans (t s : StableIdeal A) (J : StableRationalIdeal A) : dominatedLocus t (toRationalIdeal s) ∩ dominatedLocus s J ⊆ dominatedLocus t J := fun w h =>
  C.see.trans A t.1 s.1 J.1.1 t.2 s.2 J.2.1 w.1 w.2.1 h.1 h.2

theorem dominatedLocus_rationalIdealMul (s : StableIdeal A) (a b : StableRationalIdeal A) : dominatedLocus s (rationalIdealMul C a b) = dominatedLocus s a ∩ dominatedLocus s b := by
  ext w
  show A.IsDominatedAt s.1 (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1 ↔ A.IsDominatedAt s.1 a.1.1 w.1 ∧ A.IsDominatedAt s.1 b.1.1 w.1
  rw [(C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableIdeal s) (isStable_powIdeal C a.2.1 _).1 (isStable_powIdeal C b.2.1 _).1 w.1 w.2.1).1,
    isDominatedAt_powIdeal_iff L C a.2.1 b.2.2, isDominatedAt_powIdeal_iff L C b.2.1 a.2.2]

theorem inter_dominatedLocus_subset_sup (s : StableIdeal A) (a b : StableRationalIdeal A) : dominatedLocus s a ∩ dominatedLocus s b ⊆ dominatedLocus s (rationalIdealSup C a b) := fun w h =>
  (C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableIdeal s) (isStable_powIdeal C a.2.1 b.1.2).1 (isStable_powIdeal C b.2.1 a.1.2).1 w.1 w.2.1).2.1
    ((isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 h.1) ((isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 h.2)

theorem dominatedLocus_rationalIdealPow (s : StableIdeal A) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : dominatedLocus s (rationalIdealPow C a q) = dominatedLocus s a := by
  ext w
  exact isDominatedAt_powIdeal_iff L C a.2.1 (Int.lt_toNat.2 (Rat.num_pos.2 q.2))

theorem mem_dominatedLocus_of_logNorm_eq (s : StableIdeal A) (a b J J' : StableRationalIdeal A) (w : NormalizedTube A) (ha : w ∈ dominatedLocus s a) (hb : w ∈ dominatedLocus s b)
    (h : ∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') (hJ : w ∈ dominatedLocus s J) :
    w ∈ dominatedLocus s J' := by
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (isAdmissibleIdeal_stableIdeal s) w.1 w.2 (isLogRegularAtCenter_of_mem_dominatedLocus L C ha)
  let η' : NormalizedTube A := ⟨η, hη⟩
  have la : logNorm a η' = logNorm a w := by
    show Real.log (A.idealNorm a.1.1 η) / _ = Real.log (A.idealNorm a.1.1 w.1) / _
    rw [(he a.1.1 (isAdmissibleIdeal_stableRationalIdeal a)).1 ha]
  have lb : logNorm b η' = logNorm b w := by
    show Real.log (A.idealNorm b.1.1 η) / _ = Real.log (A.idealNorm b.1.1 w.1) / _
    rw [(he b.1.1 (isAdmissibleIdeal_stableRationalIdeal b)).1 hb]
  have lJ : logNorm J η' = logNorm J w := by
    show Real.log (A.idealNorm J.1.1 η) / _ = Real.log (A.idealNorm J.1.1 w.1) / _
    rw [(he J.1.1 (isAdmissibleIdeal_stableRationalIdeal J)).1 hJ]
  have e1 := h η' (by rw [la, lb])
  have e2 := h w rfl
  have e3 : logNorm J' η' = logNorm J' w := by rw [← e1, ← e2, lJ]
  have e4 : Real.log (A.idealNorm J'.1.1 η) = Real.log (A.idealNorm J'.1.1 w.1) := by
    have := stableRationalIdeal_exponent_pos J'
    have e3' : Real.log (A.idealNorm J'.1.1 η) / J'.1.2 = Real.log (A.idealNorm J'.1.1 w.1) / J'.1.2 := e3
    field_simp at e3'
    exact e3'
  exact (he J'.1.1 (isAdmissibleIdeal_stableRationalIdeal J')).2 (idealNorm_eq_of_log_eq L (isAdmissibleIdeal_stableRationalIdeal J') (isAdmissibleIdeal_stableRationalIdeal J') hη.1 w.2.1 e4)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
