import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution
namespace TeichmullerApproximation

structure TeichmullerDecomposition (A B : Type*) [CommRing A] [CommRing B] where
  p : A
  red : A →+* B
  teich : B → A
  d : A → A
  red_teich : ∀ b, red (teich b) = b
  decomp : ∀ z, z = teich (red z) + p * d z

variable {A B O : Type*} [CommRing A] [CommRing B] [CommRing O]

def TeichmullerDecomposition.approximationSeq (S : TeichmullerDecomposition A B) (f0 : B) (uinv : A) (z0 : A) : ℕ → A
  | 0 => z0
  | n + 1 => S.teich (S.red (S.approximationSeq f0 uinv z0 n)) - S.teich f0 * uinv * S.d (S.approximationSeq f0 uinv z0 n)

theorem TeichmullerDecomposition.approximationSeq_sub_succ (S : TeichmullerDecomposition A B) (f0 : B) (u uinv z0 : A) (hu : u * uinv = 1) (n : ℕ) :
    S.approximationSeq f0 uinv z0 n - S.approximationSeq f0 uinv z0 (n + 1)
      = (uinv * S.d (S.approximationSeq f0 uinv z0 n)) * (S.teich f0 + S.p * u) := by
  have hz := S.decomp (S.approximationSeq f0 uinv z0 n)
  simp only [TeichmullerDecomposition.approximationSeq]
  linear_combination hz - S.p * S.d (S.approximationSeq f0 uinv z0 n) * hu

structure TeichmullerNorms (S : TeichmullerDecomposition A B) where
  nA : A → ℝ
  nB : B → ℝ
  nA_nonneg : ∀ x, 0 ≤ nA x
  nA_add : ∀ x y, nA (x + y) ≤ max (nA x) (nA y)
  nA_neg : ∀ x, nA (-x) = nA x
  nA_mul : ∀ x y, nA (x * y) ≤ nA x * nA y
  nA_teich : ∀ b, nA (S.teich b) = nB b
  nB_red : ∀ z, nB (S.red z) ≤ nA z
  nA_d : ∀ z, nA (S.d z) ≤ nA z
  nB_add : ∀ x y, nB (x + y) ≤ max (nB x) (nB y)
  nB_neg : ∀ x, nB (-x) = nB x

variable {S : TeichmullerDecomposition A B}

theorem TeichmullerNorms.residueNorm_add_eq_of_lt (N : TeichmullerNorms S) {x e : B} (h : N.nB e < N.nB x) : N.nB (x + e) = N.nB x := by
  apply le_antisymm
  · exact (N.nB_add x e).trans (max_le le_rfl h.le)
  · have h1 := N.nB_add (x + e) (-e)
    rw [add_neg_cancel_right, N.nB_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

theorem TeichmullerNorms.norm_approximationSeq_le_max (N : TeichmullerNorms S) (f0 : B) (uinv z0 : A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf0 : N.nB f0 ≤ r) (huinv : N.nA uinv ≤ 1) (hz0 : N.nA z0 ≤ 1) (n : ℕ) :
    N.nA (S.approximationSeq f0 uinv z0 n) ≤ max (r ^ n) (N.nB (S.red (S.approximationSeq f0 uinv z0 n))) := by
  induction n with
  | zero => simp only [TeichmullerDecomposition.approximationSeq, pow_zero]; exact hz0.trans (le_max_left _ _)
  | succ n ih =>
    set z := S.approximationSeq f0 uinv z0 n with hzdef
    set e := -(S.teich f0 * uinv * S.d z) with hedef
    have hseq : S.approximationSeq f0 uinv z0 (n + 1) = S.teich (S.red z) + e := by
      simp only [TeichmullerDecomposition.approximationSeq, hedef, hzdef, sub_eq_add_neg]
    have hM := N.nA_nonneg z
    have he : N.nA e ≤ r * N.nA z := by
      rw [hedef, N.nA_neg]
      calc N.nA (S.teich f0 * uinv * S.d z) ≤ N.nA (S.teich f0 * uinv) * N.nA (S.d z) := N.nA_mul _ _
        _ ≤ (N.nA (S.teich f0) * N.nA uinv) * N.nA z := by
            apply mul_le_mul (N.nA_mul _ _) (N.nA_d _) (N.nA_nonneg _)
            exact mul_nonneg (N.nA_nonneg _) (N.nA_nonneg _)
        _ ≤ (r * 1) * N.nA z := by
            apply mul_le_mul_of_nonneg_right _ hM
            rw [N.nA_teich]
            exact mul_le_mul hf0 huinv (N.nA_nonneg _) hr0
        _ = r * N.nA z := by ring
    have hred : S.red (S.approximationSeq f0 uinv z0 (n + 1)) = S.red z + S.red e := by
      rw [hseq, map_add, S.red_teich]
    have hz1 : N.nA (S.approximationSeq f0 uinv z0 (n + 1)) ≤ max (N.nB (S.red z)) (r * N.nA z) := by
      rw [hseq]
      exact (N.nA_add _ _).trans (max_le_max (N.nA_teich _).le he)
    have hre : N.nB (S.red e) ≤ r * N.nA z := (N.nB_red e).trans he
    rw [hred]
    by_cases hc : r * N.nA z < N.nB (S.red z)
    · have heq : N.nB (S.red z + S.red e) = N.nB (S.red z) := N.residueNorm_add_eq_of_lt (lt_of_le_of_lt hre hc)
      rw [heq]
      exact hz1.trans (le_trans (max_le le_rfl hc.le) (le_max_right _ _))
    · have hc' : N.nB (S.red z) ≤ r * N.nA z := not_lt.mp hc
      have hMr : N.nA z ≤ r ^ n := by
        by_contra hlt
        have hlt' : r ^ n < N.nA z := not_le.mp hlt
        have h1 : N.nA z ≤ N.nB (S.red z) := by
          rcases le_max_iff.mp ih with h | h
          · exact absurd h (not_le.mpr hlt')
          · exact h
        have h2 : N.nA z ≤ r * N.nA z := h1.trans hc'
        have h3 : N.nA z ≤ 0 := by nlinarith
        have h4 : (0 : ℝ) ≤ r ^ n := pow_nonneg hr0 n
        linarith
      refine hz1.trans (le_trans (max_le hc' le_rfl) (le_trans ?_ (le_max_left _ _)))
      rw [pow_succ, mul_comm (r ^ n)]
      exact mul_le_mul_of_nonneg_left hMr hr0

theorem sub_teichmuller_reduction_approximationSeq_le (N : TeichmullerNorms S) (θ : A →+* O) (nO : O → ℝ) (hnO0 : ∀ x, 0 ≤ nO x)
    (hnO : ∀ x y, nO (x * y) ≤ nO x * nO y) (hθ : ∀ a, nO (θ a) ≤ N.nA a)
    (f0 : B) (u uinv : A) (hu : u * uinv = 1) (huinv : N.nA uinv ≤ 1)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hf0 : N.nB f0 ≤ r)
    (hF : θ (S.teich f0 + S.p * u) = 0) (z0 : A) (hz0 : N.nA z0 ≤ 1) (m : ℕ) :
    nO (θ z0 - θ (S.teich (S.red (S.approximationSeq f0 uinv z0 m))))
      ≤ nO (θ S.p) * max (N.nB (S.red (S.approximationSeq f0 uinv z0 m))) (r ^ m) := by
  have hcong : ∀ n, θ (S.approximationSeq f0 uinv z0 n) = θ z0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have h := congrArg θ (S.approximationSeq_sub_succ f0 u uinv z0 hu n)
      rw [map_sub, map_mul, hF, mul_zero, sub_eq_zero] at h
      exact h.symm
  set zm := S.approximationSeq f0 uinv z0 m
  have hdec : θ z0 - θ (S.teich (S.red zm)) = θ S.p * θ (S.d zm) := by
    rw [← hcong m, ← map_sub, ← map_mul]
    congr 1
    have := S.decomp zm
    linear_combination this
  rw [hdec]
  have hb := N.norm_approximationSeq_le_max f0 uinv z0 r hr0 hr1 hf0 huinv hz0 m
  calc nO (θ S.p * θ (S.d zm)) ≤ nO (θ S.p) * nO (θ (S.d zm)) := hnO _ _
    _ ≤ nO (θ S.p) * N.nA zm :=
        mul_le_mul_of_nonneg_left ((hθ _).trans (N.nA_d _)) (hnO0 _)
    _ ≤ nO (θ S.p) * max (N.nB (S.red zm)) (r ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (hnO0 _)
        rw [max_comm]; exact hb

end TeichmullerApproximation
end Desingularization.LogResolution.ExistenceOfResolution
