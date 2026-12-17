import Foliation.Curves.Local.ThickTowers.RescaledDerivative

namespace Foliation.Curves.Local.ThickTowers

open Polynomial Finset Matrix

variable {K : Type*} [Field K]

noncomputable def companionPoly {q : ℕ} (c : Fin q → K) : K[X] := X ^ q - ∑ s : Fin q, C (c s) * X ^ (s : ℕ)

theorem companionPoly_monic {q : ℕ} (c : Fin q → K) : (companionPoly c).Monic :=
  monic_X_pow_sub (degree_sum_fin_lt c)

theorem companionPoly_natDegree {q : ℕ} (c : Fin q → K) : (companionPoly c).natDegree = q := by
  have h : (companionPoly c).degree = q := by
    unfold companionPoly
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact degree_sum_fin_lt c
  exact natDegree_eq_of_degree_eq_some h

theorem coeff_companionPoly {q : ℕ} (c : Fin q → K) (s : Fin q) : (companionPoly c).coeff (s : ℕ) = - c s := by
  unfold companionPoly
  rw [coeff_sub, coeff_X_pow, if_neg (by omega), finsetSum_coeff, zero_sub, neg_inj]
  rw [sum_eq_single s]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro b _ hb
    rw [coeff_C_mul_X_pow, if_neg (fun h => hb (Fin.ext h.symm))]
  · intro h; exact absurd (mem_univ s) h

theorem eval_companionPoly {q : ℕ} (c : Fin q → K) (l : K) :
    (companionPoly c).eval l = l ^ q - ∑ s : Fin q, c s * l ^ (s : ℕ) := by
  simp [companionPoly, eval_finsetSum]

theorem companionMatrix_mulVec_powers_of_root {q : ℕ} (c : Fin q → K) (l : K) (hl : (companionPoly c).eval l = 0) :
    (companionMatrix c).mulVec (fun t : Fin q => l ^ (t : ℕ)) = l • (fun t : Fin q => l ^ (t : ℕ)) := by
  rw [eval_companionPoly, sub_eq_zero] at hl
  funext t
  simp only [companionMatrix, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp only [ite_mul, _root_.one_mul, MulZeroClass.zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [pow_succ]; ring
  · have ht : t.val + 1 = q := by have := t.isLt; omega
    have hq : l ^ q = l ^ (t.val + 1) := by rw [ht]
    rw [← hl, hq, pow_succ]; ring

theorem companionMatrix_pow_mulVec_powers_of_root {q : ℕ} (c : Fin q → K) (l : K) (hl : (companionPoly c).eval l = 0) (n : ℕ) :
    ((companionMatrix c) ^ n).mulVec (fun t : Fin q => l ^ (t : ℕ)) = l ^ n • (fun t : Fin q => l ^ (t : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, companionMatrix_mulVec_powers_of_root c l hl, smul_smul, pow_succ',
      mul_comm]

theorem companionMatrix_pow_mulVec_of_coeff_zero {q : ℕ} (c : Fin q → K) (hc : ∀ s, c s = 0) (n : ℕ) (u : Fin q → K)
    (t : Fin q) : ((companionMatrix c) ^ n).mulVec u t = if h : t.val + n < q then u ⟨t.val + n, h⟩ else 0 := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih]
    simp only [companionMatrix, Matrix.mulVec, dotProduct, hc]
    by_cases h1 : t.val + n < q
    · rw [dif_pos h1]
      by_cases h2 : t.val + n + 1 < q
      · rw [dif_pos (show t.val + (n + 1) < q by omega)]
        simp only [dif_pos h2, ite_mul, _root_.one_mul, MulZeroClass.zero_mul, sum_ite_eq', mem_univ, if_true]
        rfl
      · rw [dif_neg (show ¬ t.val + (n + 1) < q by omega)]
        simp [dif_neg h2]
    · rw [dif_neg h1, dif_neg (by omega)]

theorem isNilpotent_companionMatrix_iff {q : ℕ} (c : Fin q → K) : IsNilpotent (companionMatrix c) ↔ ∀ s, c s = 0 := by
  constructor
  · intro hN
    by_contra hne
    push Not at hne
    obtain ⟨s0, hs0⟩ := hne
    let A := AlgebraicClosure K
    let f : K →+* A := algebraMap K A
    let c' : Fin q → A := fun s => f (c s)
    have hmap : companionMatrix c' = (companionMatrix c).map f := by
      ext t s
      simp only [companionMatrix, Matrix.map_apply, c']
      split_ifs <;> simp
    have hN' : IsNilpotent (companionMatrix c') := by
      rw [hmap, ← RingHom.mapMatrix_apply]; exact hN.map _

    have hroot : ∃ l : A, l ≠ 0 ∧ (companionPoly c').eval l = 0 := by
      by_contra hno
      push Not at hno
      have hmon := companionPoly_monic c'
      have hcard : (companionPoly c').roots.card = (companionPoly c').natDegree := IsAlgClosed.card_roots_eq_natDegree
      have hrep : (companionPoly c').roots = Multiset.replicate q 0 := by
        rw [Multiset.eq_replicate]
        refine ⟨by rw [hcard, companionPoly_natDegree], fun b hb => ?_⟩
        by_contra hb0
        exact hno b hb0 ((mem_roots hmon.ne_zero).mp hb)
      have hP := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
      rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, _root_.map_zero, sub_zero] at hP
      have hco := coeff_companionPoly c' s0
      rw [← hP, coeff_X_pow, if_neg (by omega), zero_eq_neg] at hco
      exact hs0 ((_root_.map_eq_zero f).mp hco)
    obtain ⟨l, hl0, hl⟩ := hroot
    obtain ⟨n, hn⟩ := hN'
    have hv := companionMatrix_pow_mulVec_powers_of_root c' l hl n
    rw [hn, Matrix.zero_mulVec] at hv
    have h0 := congrFun hv ⟨0, by have := s0.isLt; omega⟩
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, pow_zero, _root_.mul_one] at h0
    exact hl0 (pow_eq_zero_iff'.mp h0.symm).1
  · intro hc
    refine ⟨q, ?_⟩
    ext t s
    have h := companionMatrix_pow_mulVec_of_coeff_zero c hc q (Pi.single s 1) t
    rw [dif_neg (by omega)] at h
    rw [Matrix.zero_apply, ← h]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end Foliation.Curves.Local.ThickTowers
