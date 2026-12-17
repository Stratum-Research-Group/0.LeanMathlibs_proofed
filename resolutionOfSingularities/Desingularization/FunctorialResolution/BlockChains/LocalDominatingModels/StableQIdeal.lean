import Desingularization.SemistableReduction.LocalDominatingModels.StableQIdeal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocusPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Type u := {p : Desingularization.LogRegularModels.IdealSheaf k A.K × ℕ // A.IsStable p.1 ∧ 0 < p.2}
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Type u := {J : Desingularization.LogRegularModels.IdealSheaf k A.K // A.IsStable J}
noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : ℝ := Real.log (A.idealNorm J.1.1 w.1) / J.1.2
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : Set (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) := {w | A.ModelBoundsTaylorNorm s.1 J.1.1 w.1}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : A.F.IsAdmissibleIdeal A.space J.1.1 := J.2.1.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) : A.F.IsAdmissibleIdeal A.space s.1 := s.2.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : (0 : ℝ) < J.1.2 := Nat.cast_pos.2 J.2.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 a a h h).2.2 n
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_mulIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_addIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (addIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).2.1

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A := ⟨(A.unitIdeal, 1), (C.see.st A).1, one_pos⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.uniformizerQIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A := ⟨(A.F.π, 1), (C.see.st A).2.1, one_pos⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mulQIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A :=
  ⟨(mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.supQIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A :=
  ⟨(addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_addIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.ratPowQIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (q : {q : ℚ // 0 < q}) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A :=
  ⟨(powIdeal a.1.1 q.1.num.toNat, a.1.2 * q.1.den), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _, Nat.mul_pos a.2.2 q.1.den_pos⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A := ⟨(s.1, 1), s.2, one_pos⟩
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.trivialModel (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A := ⟨A.unitIdeal, (C.see.st A).1⟩

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k)
include L C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_nonpos (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J w ≤ 0 :=
  div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J) w.2.1).le (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_le_one L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J).1 w.2.1),
    Nat.cast_nonneg _⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_oneQIdeal (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C) w = 0 := by
  show Real.log (A.idealNorm A.unitIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_unitIdeal L w.2.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)).1]; simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_uniformizerQIdeal (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.uniformizerQIdeal C) w = -1 := by
  show Real.log (A.idealNorm A.F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [show A.idealNorm A.F.π w.1 = Real.exp (-1) from w.2.2, Real.log_exp]; simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_mulQIdeal (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mulQIdeal C a b) w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w + _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w := by
  have ha := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a; have hb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal b
  have pa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L ha w.2.1; have pb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hb w.2.1
  have na := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos a; have nb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos b
  show Real.log (A.idealNorm (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    Real.log (A.idealNorm a.1.1 w.1) / a.1.2 + Real.log (A.idealNorm b.1.1 w.1) / b.1.2
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_mulIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _).1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _).1.1 w.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L ha.1 w.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L hb.1 w.2.1,
    Real.log_mul (pow_pos pa _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_supQIdeal (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.supQIdeal C a b) w = max (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w) := by
  have ha := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a; have hb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal b
  have pa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L ha w.2.1; have pb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hb w.2.1
  have na := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos a; have nb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos b
  show Real.log (A.idealNorm (addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    max (Real.log (A.idealNorm a.1.1 w.1) / a.1.2) (Real.log (A.idealNorm b.1.1 w.1) / b.1.2)
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_addIdeal L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _).1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _).1.1 w.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L ha.1 w.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L hb.1 w.2.1]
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_ratPowQIdeal (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (q : {q : ℚ // 0 < q}) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.ratPowQIdeal C a q) w = (q.1 : ℝ) * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w := by
  have ha := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a
  have na := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos a
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  show Real.log (A.idealNorm (powIdeal a.1.1 q.1.num.toNat) w.1) / ((a.1.2 * q.1.den : ℕ) : ℝ) =
    (q.1 : ℝ) * (Real.log (A.idealNorm a.1.1 w.1) / a.1.2)
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal L ha.1 w.2.1, Real.log_pow]
  have e : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  have hd : (0 : ℝ) < q.1.den := Nat.cast_pos.2 q.1.den_pos
  rw [e, Rat.cast_def]
  push_cast
  field_simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus {s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A} {a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A} {w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A} (h : w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s a) : IsLogRegularAtCenterOnBlowup A.F s.1 w.1 :=
  (C.see.ops A s.1 a.1.1 a.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a) w.1 w.2.1).2.2.2.2.1 h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff {s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A} {a : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) {n : ℕ} (hn : 0 < n) {w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A} :
    A.ModelBoundsTaylorNorm s.1 (powIdeal a n) w.1 ↔ A.ModelBoundsTaylorNorm s.1 a w.1 :=
  (C.see.ops A s.1 a a (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) ha.1 ha.1 w.1 w.2.1).2.2.1 n hn

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_subset_oneQIdeal (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C) := fun w h =>
  (C.see.ops A s.1 A.unitIdeal A.unitIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) w.1 w.2.1).2.2.2.1.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus L C h)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal {s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A} {w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A} (h : w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) : IsLogRegularAtCenterOnBlowup A.F s.1 w.1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus L C h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_qIdealOfModel (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C) ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel s) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) w.1 w.2.1).2.2.2.2.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C h)).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_oneQIdeal_subset_uniformizerQIdeal (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C) ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.uniformizerQIdeal C) := fun w h =>
  ((C.see.ops A s.1 A.unitIdeal A.unitIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.oneQIdeal C)) w.1 w.2.1).2.2.2.2.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus_oneQIdeal L C h)).2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_trans (t s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (J : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus t (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel s) ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus t J := fun w h =>
  C.see.trans A t.1 s.1 J.1.1 t.2 s.2 J.2.1 w.1 w.2.1 h.1 h.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_mulQIdeal (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mulQIdeal C a b) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s a ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s b := by
  ext w
  show A.ModelBoundsTaylorNorm s.1 (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1 ↔ A.ModelBoundsTaylorNorm s.1 a.1.1 w.1 ∧ A.ModelBoundsTaylorNorm s.1 b.1.1 w.1
  rw [(C.see.ops A s.1 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 _).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 _).1 w.1 w.2.1).1,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.inter_dominatedLocus_subset_supQIdeal (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s a ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s b ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.supQIdeal C a b) := fun w h =>
  (C.see.ops A s.1 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C a.2.1 b.1.2).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isStable_powIdeal C b.2.1 a.1.2).1 w.1 w.2.1).2.1
    ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 b.2.2).2 h.1) ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C b.2.1 a.2.2).2 h.2)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus_ratPowQIdeal (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (a : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (q : {q : ℚ // 0 < q}) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.ratPowQIdeal C a q) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s a := by
  ext w
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.modelBoundsTaylorNorm_powIdeal_iff L C a.2.1 (Int.lt_toNat.2 (Rat.num_pos.2 q.2))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.mem_dominatedLocus_of_logNorm_sub_eq (s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel A) (a b J J' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal A) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) (ha : w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s a) (hb : w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s b)
    (h : ∀ w', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w' - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J w' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J' w') (hJ : w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J) :
    w ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J' := by
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableModel s) w.1 w.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isGoodAtCenter_of_mem_dominatedLocus L C ha)
  let η' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A := ⟨η, hη⟩
  have la : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a η' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w := by
    show Real.log (A.idealNorm a.1.1 η) / _ = Real.log (A.idealNorm a.1.1 w.1) / _
    rw [(he a.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal a)).1 ha]
  have lb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b η' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w := by
    show Real.log (A.idealNorm b.1.1 η) / _ = Real.log (A.idealNorm b.1.1 w.1) / _
    rw [(he b.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal b)).1 hb]
  have lJ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J η' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J w := by
    show Real.log (A.idealNorm J.1.1 η) / _ = Real.log (A.idealNorm J.1.1 w.1) / _
    rw [(he J.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J)).1 hJ]
  have e1 := h η' (by rw [la, lb])
  have e2 := h w rfl
  have e3 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J' η' = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J' w := by rw [← e1, ← e2, lJ]
  have e4 : Real.log (A.idealNorm J'.1.1 η) = Real.log (A.idealNorm J'.1.1 w.1) := by
    have := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.stableQIdeal_denom_pos J'
    have e3' : Real.log (A.idealNorm J'.1.1 η) / J'.1.2 = Real.log (A.idealNorm J'.1.1 w.1) / J'.1.2 := e3
    field_simp at e3'
    exact e3'
  exact (he J'.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J')).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_eq_of_log_eq L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J') (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isAdmissibleIdeal_stableQIdeal J') hη.1 w.2.1 e4)

end
end Desingularization.SemistableReduction.Cubes.LogNorm
