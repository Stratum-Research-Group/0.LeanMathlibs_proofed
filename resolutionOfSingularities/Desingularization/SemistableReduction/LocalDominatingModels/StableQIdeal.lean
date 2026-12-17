import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LocusPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A : LocalizedFrame k}

abbrev StableQIdeal (A : LocalizedFrame k) : Type u := {p : Desingularization.LogRegularModels.IdealSheaf k A.K × ℕ // A.IsStable p.1 ∧ 0 < p.2}
abbrev StableModel (A : LocalizedFrame k) : Type u := {J : Desingularization.LogRegularModels.IdealSheaf k A.K // A.IsStable J}
noncomputable def logNorm (J : StableQIdeal A) (w : LocusPoint A) : ℝ := Real.log (A.idealNorm J.1.1 w.1) / J.1.2
def dominatedLocus (s : StableModel A) (J : StableQIdeal A) : Set (LocusPoint A) := {w | A.ModelBoundsTaylorNorm s.1 J.1.1 w.1}

theorem isAdmissibleIdeal_stableQIdeal (J : StableQIdeal A) : A.F.IsAdmissibleIdeal A.space J.1.1 := J.2.1.1
theorem isAdmissibleIdeal_stableModel (s : StableModel A) : A.F.IsAdmissibleIdeal A.space s.1 := s.2.1
theorem stableQIdeal_denom_pos (J : StableQIdeal A) : (0 : ℝ) < J.1.2 := Nat.cast_pos.2 J.2.2

theorem isStable_powIdeal (C : NormCalculus k) {a : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 a a h h).2.2 n
theorem isStable_mulIdeal (C : NormCalculus k) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).1
theorem isStable_addIdeal (C : NormCalculus k) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (addIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).2.1

def oneQIdeal (C : NormCalculus k) : StableQIdeal A := ⟨(A.unitIdeal, 1), (C.see.st A).1, one_pos⟩
def uniformizerQIdeal (C : NormCalculus k) : StableQIdeal A := ⟨(A.F.π, 1), (C.see.st A).2.1, one_pos⟩
def mulQIdeal (C : NormCalculus k) (a b : StableQIdeal A) : StableQIdeal A :=
  ⟨(mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_mulIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def supQIdeal (C : NormCalculus k) (a b : StableQIdeal A) : StableQIdeal A :=
  ⟨(addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_addIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def ratPowQIdeal (C : NormCalculus k) (a : StableQIdeal A) (q : {q : ℚ // 0 < q}) : StableQIdeal A :=
  ⟨(powIdeal a.1.1 q.1.num.toNat, a.1.2 * q.1.den), isStable_powIdeal C a.2.1 _, Nat.mul_pos a.2.2 q.1.den_pos⟩
def qIdealOfModel (s : StableModel A) : StableQIdeal A := ⟨(s.1, 1), s.2, one_pos⟩
def trivialModel (C : NormCalculus k) : StableModel A := ⟨A.unitIdeal, (C.see.st A).1⟩

section
variable (L : LocalAlgebraInputs k) (C : NormCalculus k)
include L C

theorem logNorm_nonpos (J : StableQIdeal A) (w : LocusPoint A) : logNorm J w ≤ 0 :=
  div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (idealNorm_pos L (isAdmissibleIdeal_stableQIdeal J) w.2.1).le (idealNorm_le_one L (isAdmissibleIdeal_stableQIdeal J).1 w.2.1),
    Nat.cast_nonneg _⟩)

theorem logNorm_oneQIdeal (w : LocusPoint A) : logNorm (oneQIdeal C) w = 0 := by
  show Real.log (A.idealNorm A.unitIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [idealNorm_unitIdeal L w.2.1 (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)).1]; simp

theorem logNorm_uniformizerQIdeal (w : LocusPoint A) : logNorm (uniformizerQIdeal C) w = -1 := by
  show Real.log (A.idealNorm A.F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [show A.idealNorm A.F.π w.1 = Real.exp (-1) from w.2.2, Real.log_exp]; simp

theorem logNorm_mulQIdeal (a b : StableQIdeal A) (w : LocusPoint A) : logNorm (mulQIdeal C a b) w = logNorm a w + logNorm b w := by
  have ha := isAdmissibleIdeal_stableQIdeal a; have hb := isAdmissibleIdeal_stableQIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableQIdeal_denom_pos a; have nb := stableQIdeal_denom_pos b
  show Real.log (A.idealNorm (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    Real.log (A.idealNorm a.1.1 w.1) / a.1.2 + Real.log (A.idealNorm b.1.1 w.1) / b.1.2
  rw [idealNorm_mulIdeal L (isStable_powIdeal C a.2.1 _).1.1 (isStable_powIdeal C b.2.1 _).1.1 w.2.1, idealNorm_powIdeal L ha.1 w.2.1, idealNorm_powIdeal L hb.1 w.2.1,
    Real.log_mul (pow_pos pa _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem logNorm_supQIdeal (a b : StableQIdeal A) (w : LocusPoint A) : logNorm (supQIdeal C a b) w = max (logNorm a w) (logNorm b w) := by
  have ha := isAdmissibleIdeal_stableQIdeal a; have hb := isAdmissibleIdeal_stableQIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableQIdeal_denom_pos a; have nb := stableQIdeal_denom_pos b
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

theorem logNorm_ratPowQIdeal (a : StableQIdeal A) (q : {q : ℚ // 0 < q}) (w : LocusPoint A) : logNorm (ratPowQIdeal C a q) w = (q.1 : ℝ) * logNorm a w := by
  have ha := isAdmissibleIdeal_stableQIdeal a
  have na := stableQIdeal_denom_pos a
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

theorem isGoodAtCenter_of_mem_dominatedLocus {s : StableModel A} {a : StableQIdeal A} {w : LocusPoint A} (h : w ∈ dominatedLocus s a) : IsLogRegularAtCenterOnBlowup A.F s.1 w.1 :=
  (C.see.ops A s.1 a.1.1 a.1.1 (isAdmissibleIdeal_stableModel s) (isAdmissibleIdeal_stableQIdeal a) (isAdmissibleIdeal_stableQIdeal a) w.1 w.2.1).2.2.2.2.1 h

theorem modelBoundsTaylorNorm_powIdeal_iff {s : StableModel A} {a : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) {n : ℕ} (hn : 0 < n) {w : LocusPoint A} :
    A.ModelBoundsTaylorNorm s.1 (powIdeal a n) w.1 ↔ A.ModelBoundsTaylorNorm s.1 a w.1 :=
  (C.see.ops A s.1 a a (isAdmissibleIdeal_stableModel s) ha.1 ha.1 w.1 w.2.1).2.2.1 n hn

theorem dominatedLocus_subset_oneQIdeal (s : StableModel A) (J : StableQIdeal A) : dominatedLocus s J ⊆ dominatedLocus s (oneQIdeal C) := fun w h =>
  (C.see.ops A s.1 A.unitIdeal A.unitIdeal (isAdmissibleIdeal_stableModel s) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) w.1 w.2.1).2.2.2.1.2 (isGoodAtCenter_of_mem_dominatedLocus L C h)

theorem isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal {s : StableModel A} {w : LocusPoint A} (h : w ∈ dominatedLocus s (oneQIdeal C)) : IsLogRegularAtCenterOnBlowup A.F s.1 w.1 := isGoodAtCenter_of_mem_dominatedLocus L C h

theorem dominatedLocus_oneQIdeal_subset_qIdealOfModel (s : StableModel A) : dominatedLocus s (oneQIdeal C) ⊆ dominatedLocus s (qIdealOfModel s) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (isAdmissibleIdeal_stableModel s) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) w.1 w.2.1).2.2.2.2.2 (isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C h)).1

theorem dominatedLocus_oneQIdeal_subset_uniformizerQIdeal (s : StableModel A) : dominatedLocus s (oneQIdeal C) ⊆ dominatedLocus s (uniformizerQIdeal C) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (isAdmissibleIdeal_stableModel s) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) (isAdmissibleIdeal_stableQIdeal (oneQIdeal C)) w.1 w.2.1).2.2.2.2.2 (isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C h)).2

theorem dominatedLocus_trans (t s : StableModel A) (J : StableQIdeal A) : dominatedLocus t (qIdealOfModel s) ∩ dominatedLocus s J ⊆ dominatedLocus t J := fun w h =>
  C.see.trans A t.1 s.1 J.1.1 t.2 s.2 J.2.1 w.1 w.2.1 h.1 h.2

theorem dominatedLocus_mulQIdeal (s : StableModel A) (a b : StableQIdeal A) : dominatedLocus s (mulQIdeal C a b) = dominatedLocus s a ∩ dominatedLocus s b := by
  ext w
  show A.ModelBoundsTaylorNorm s.1 (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1 ↔ A.ModelBoundsTaylorNorm s.1 a.1.1 w.1 ∧ A.ModelBoundsTaylorNorm s.1 b.1.1 w.1
  rw [(C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableModel s) (isStable_powIdeal C a.2.1 _).1 (isStable_powIdeal C b.2.1 _).1 w.1 w.2.1).1,
    modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2, modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2]

theorem inter_dominatedLocus_subset_supQIdeal (s : StableModel A) (a b : StableQIdeal A) : dominatedLocus s a ∩ dominatedLocus s b ⊆ dominatedLocus s (supQIdeal C a b) := fun w h =>
  (C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableModel s) (isStable_powIdeal C a.2.1 b.1.2).1 (isStable_powIdeal C b.2.1 a.1.2).1 w.1 w.2.1).2.1
    ((modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2).2 h.1) ((modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2).2 h.2)

theorem dominatedLocus_ratPowQIdeal (s : StableModel A) (a : StableQIdeal A) (q : {q : ℚ // 0 < q}) : dominatedLocus s (ratPowQIdeal C a q) = dominatedLocus s a := by
  ext w
  exact modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 (Int.lt_toNat.2 (Rat.num_pos.2 q.2))

theorem mem_dominatedLocus_of_logNorm_sub_eq (s : StableModel A) (a b J J' : StableQIdeal A) (w : LocusPoint A) (ha : w ∈ dominatedLocus s a) (hb : w ∈ dominatedLocus s b)
    (h : ∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') (hJ : w ∈ dominatedLocus s J) :
    w ∈ dominatedLocus s J' := by
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (isAdmissibleIdeal_stableModel s) w.1 w.2 (isGoodAtCenter_of_mem_dominatedLocus L C ha)
  let η' : LocusPoint A := ⟨η, hη⟩
  have la : logNorm a η' = logNorm a w := by
    show Real.log (A.idealNorm a.1.1 η) / _ = Real.log (A.idealNorm a.1.1 w.1) / _
    rw [(he a.1.1 (isAdmissibleIdeal_stableQIdeal a)).1 ha]
  have lb : logNorm b η' = logNorm b w := by
    show Real.log (A.idealNorm b.1.1 η) / _ = Real.log (A.idealNorm b.1.1 w.1) / _
    rw [(he b.1.1 (isAdmissibleIdeal_stableQIdeal b)).1 hb]
  have lJ : logNorm J η' = logNorm J w := by
    show Real.log (A.idealNorm J.1.1 η) / _ = Real.log (A.idealNorm J.1.1 w.1) / _
    rw [(he J.1.1 (isAdmissibleIdeal_stableQIdeal J)).1 hJ]
  have e1 := h η' (by rw [la, lb])
  have e2 := h w rfl
  have e3 : logNorm J' η' = logNorm J' w := by rw [← e1, ← e2, lJ]
  have e4 : Real.log (A.idealNorm J'.1.1 η) = Real.log (A.idealNorm J'.1.1 w.1) := by
    have := stableQIdeal_denom_pos J'
    have e3' : Real.log (A.idealNorm J'.1.1 η) / J'.1.2 = Real.log (A.idealNorm J'.1.1 w.1) / J'.1.2 := e3
    field_simp at e3'
    exact e3'
  exact (he J'.1.1 (isAdmissibleIdeal_stableQIdeal J')).2 (idealNorm_eq_of_log_eq L (isAdmissibleIdeal_stableQIdeal J') (isAdmissibleIdeal_stableQIdeal J') hη.1 w.2.1 e4)

end
end Desingularization.SemistableReduction.Cubes.LogNorm
