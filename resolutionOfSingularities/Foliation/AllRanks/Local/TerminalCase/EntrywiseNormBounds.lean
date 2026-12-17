import Foliation.AllRanks.Local.TerminalCase.UnitBallLatticeBasis

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def EntriesNormLe {m n : Type*} (A : Matrix m n Ω) (c : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ c

theorem EntriesNormLe.mono {m n : Type*} {A : Matrix m n Ω} {c d : ℝ} (h : EntriesNormLe A c) (hcd : c ≤ d) : EntriesNormLe A d :=
  fun i j => (h i j).trans hcd

theorem EntriesNormLe.add {m n : Type*} {A B : Matrix m n Ω} {c : ℝ} (hA : EntriesNormLe A c) (hB : EntriesNormLe B c) : EntriesNormLe (A + B) c :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem EntriesNormLe.neg {m n : Type*} {A : Matrix m n Ω} {c : ℝ} (hA : EntriesNormLe A c) : EntriesNormLe (-A) c :=
  fun i j => by simpa using hA i j

theorem EntriesNormLe.sub {m n : Type*} {A B : Matrix m n Ω} {c : ℝ} (hA : EntriesNormLe A c) (hB : EntriesNormLe B c) : EntriesNormLe (A - B) c := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem EntriesNormLe.mul {m n o : Type*} [Fintype n] {A : Matrix m n Ω} {B : Matrix n o Ω} {c d : ℝ}
    (hA : EntriesNormLe A c) (hB : EntriesNormLe B d) (hc : 0 ≤ c) (hd : 0 ≤ d) : EntriesNormLe (A * B) (c * d) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hc

theorem EntriesNormLe.smul {m n : Type*} {A : Matrix m n Ω} {c : ℝ} (hA : EntriesNormLe A c) (r : Ω) : EntriesNormLe (r • A) (‖r‖ * c) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg r)

theorem EntriesNormLe.sum {m n ι : Type*} (s : Finset ι) {A : ι → Matrix m n Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, EntriesNormLe (A i) c) : EntriesNormLe (∑ i ∈ s, A i) c := fun a b => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i hi => h i hi a b

theorem entriesNormLe_one {n : Type*} [DecidableEq n] : EntriesNormLe (1 : Matrix n n Ω) 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

variable (Ω) in

def normLtOneIdeal : Ideal (normLeOneSubring Ω) where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' := by
    intro a b ha hb
    change ‖(a : Ω)‖ < 1 at ha
    change ‖(b : Ω)‖ < 1 at hb
    change ‖(a : Ω) + (b : Ω)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    show ‖((c * x : normLeOneSubring Ω) : Ω)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * ‖(x : Ω)‖ := mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rw [_root_.one_mul]; exact hx

theorem norm_det_one_add_eq_one_and_inv_bounded {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n Ω)
    (hX : ∀ i j, ‖X i j‖ < 1) : ‖(1 + X).det‖ = 1 ∧ EntriesNormLe (1 + X)⁻¹ 1 := by
  let X' : Matrix n n (normLeOneSubring Ω) := fun i j => ⟨X i j, (hX i j).le⟩
  have hmap : (normLeOneSubring Ω).subtype.mapMatrix (1 + X') = 1 + X := by
    rw [_root_.map_add, _root_.map_one]; rfl
  have hdet : ((1 + X').det : Ω) = (1 + X).det := by
    rw [← hmap, ← RingHom.map_det]; rfl
  have hq : (Ideal.Quotient.mk (normLtOneIdeal Ω)).mapMatrix (1 + X') = 1 := by
    rw [_root_.map_add, _root_.map_one]
    have : (Ideal.Quotient.mk (normLtOneIdeal Ω)).mapMatrix X' = 0 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX i j)
    rw [this, add_zero]
  have hdm : (1 + X').det - 1 ∈ normLtOneIdeal Ω := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, RingHom.map_det, hq, Matrix.det_one, _root_.map_one, sub_self]
  have hsmall : ‖(1 + X).det - 1‖ < 1 := by
    have : ‖(((1 + X').det - 1 : normLeOneSubring Ω) : Ω)‖ < 1 := hdm
    rwa [AddSubgroupClass.coe_sub, hdet, OneMemClass.coe_one] at this
  have hd1 : ‖(1 + X).det‖ = 1 := by
    have e : (1 + X).det = 1 + ((1 + X).det - 1) := by ring
    rw [e]
    have h1 : ‖(1 : Ω)‖ = 1 := norm_one
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hsmall.ne'), h1]
    exact max_eq_left hsmall.le
  refine ⟨hd1, fun i j => ?_⟩
  have hd0 : (1 + X).det ≠ 0 := by intro h; rw [h, norm_zero] at hd1; exact zero_ne_one hd1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul]
  have hadj : (1 + X).adjugate = (normLeOneSubring Ω).subtype.mapMatrix (1 + X').adjugate := by
    rw [RingHom.map_adjugate, hmap]
  have ha : ‖(1 + X).adjugate i j‖ ≤ 1 := by
    rw [hadj]; exact ((1 + X').adjugate i j).2
  have hinv : Ring.inverse (1 + X).det = ((1 + X).det)⁻¹ := Ring.inverse_eq_inv _
  rw [hinv, norm_inv, hd1, inv_one, _root_.one_mul]
  exact ha

theorem isUnit_det_and_inv_bound_of_near {n : Type} [Fintype n] [DecidableEq n] (T S : Matrix n n Ω) (hT : IsUnit T.det)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hTb : EntriesNormLe T⁻¹ C) (hST : EntriesNormLe (S - T) η) (hsmall : C * η < 1) :
    IsUnit S.det ∧ EntriesNormLe S⁻¹ C ∧ EntriesNormLe (S⁻¹ - T⁻¹) (C * η * C) := by
  set X := T⁻¹ * (S - T) with hXdef
  have hXb : EntriesNormLe X (C * η) := hTb.mul hST hC hη
  have hX1 : ∀ i j, ‖X i j‖ < 1 := fun i j => (hXb i j).trans_lt hsmall
  obtain ⟨hd1, hinvb⟩ := norm_det_one_add_eq_one_and_inv_bounded X hX1
  have hS : S = T * (1 + X) := by
    rw [hXdef, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT,
      Matrix.one_mul]; abel
  have hu : IsUnit (1 + X).det := by
    have : (1 + X).det ≠ 0 := by intro h; rw [h, norm_zero] at hd1; exact zero_ne_one hd1
    exact isUnit_iff_ne_zero.mpr this
  have hSu : IsUnit S.det := by rw [hS, Matrix.det_mul]; exact hT.mul hu
  have hSi : S⁻¹ = (1 + X)⁻¹ * T⁻¹ := by rw [hS, Matrix.mul_inv_rev]
  refine ⟨hSu, ?_, ?_⟩
  · rw [hSi]; have := hinvb.mul hTb zero_le_one hC; rwa [_root_.one_mul] at this
  · have e1 : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ hu
    have e2 : (1 + X)⁻¹ - 1 = -((1 + X)⁻¹ * X) := by
      have h := e1
      rw [Matrix.mul_add, Matrix.mul_one] at h
      have : (1 + X)⁻¹ - 1 + (1 + X)⁻¹ * X = 0 := by rw [sub_add_eq_add_sub, h, sub_self]
      exact eq_neg_of_add_eq_zero_left this
    have e3 : S⁻¹ - T⁻¹ = -((1 + X)⁻¹ * X * T⁻¹) := by
      rw [hSi, show (1 + X)⁻¹ * T⁻¹ - T⁻¹ = ((1 + X)⁻¹ - 1) * T⁻¹ by rw [_root_.sub_mul, Matrix.one_mul],
        e2, _root_.neg_mul]
    rw [e3]
    refine EntriesNormLe.neg ?_
    have := (hinvb.mul hXb zero_le_one (mul_nonneg hC hη)).mul hTb (by positivity) hC
    rwa [_root_.one_mul] at this

end Foliation.AllRanks.Local.TerminalCase
