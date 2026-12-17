import Desingularization.LogResolution.AdditivePolynomials.StabilizerConstantCoeff
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

def IsLevelAtLeast {R : Type u} [CommRing R] (r : ℕ) (c : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a l : Fin m, (l : ℕ) < a → (a : ℕ) < l + r → c a l = 0

theorem mul_apply_eq_add_of_isLevelAtLeast {R : Type u} [CommRing R] {r : ℕ} {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) (hgl : IsLevelAtLeast r g) (a l : Fin m) (h1 : (l : ℕ) < a)
    (h2 : (a : ℕ) ≤ l + r) : (g * h) a l = g a l + h a l := by
  have hal : a ≠ l := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  rw [Matrix.mul_apply, Fintype.sum_eq_add a l hal]
  · rw [hg.1, hh.1, one_mul, mul_one, add_comm]
  · rintro b ⟨hba, hbl⟩
    rcases lt_or_gt_of_ne hba with hb | hb
    · rcases lt_or_gt_of_ne hbl with hb' | hb'
      · rw [hh.2 b l hb', mul_zero]
      · rw [hgl a b hb (by have : (l : ℕ) < b := hb'; omega), zero_mul]
    · rw [hg.2 a b hb, zero_mul]

theorem isLevelAtLeast_mul {R : Type u} [CommRing R] {r : ℕ} {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) (hgl : IsLevelAtLeast r g) (hhl : IsLevelAtLeast r h) : IsLevelAtLeast r (g * h) := by
  intro a l h1 h2
  rw [mul_apply_eq_add_of_isLevelAtLeast hg hh hgl a l h1 h2.le, hgl a l h1 h2, hhl a l h1 h2, add_zero]

theorem inv_apply_eq_neg_of_isLevelAtLeast {R : Type u} [CommRing R] {r : ℕ} {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hgl : IsLevelAtLeast r g) (a l : Fin m) (h1 : (l : ℕ) < a) (h2 : (a : ℕ) ≤ l + r) :
    g⁻¹ a l = - g a l := by
  have := mul_apply_eq_add_of_isLevelAtLeast hg (isLowerUnitriangular_inv hg) hgl a l h1 h2
  rw [mul_inv_eq_one_of_isLowerUnitriangular hg, Matrix.one_apply_ne (fun e => by rw [e] at h1; exact lt_irrefl _ h1)] at this
  linear_combination -this

theorem isLevelAtLeast_inv {R : Type u} [CommRing R] {r : ℕ} {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hgl : IsLevelAtLeast r g) : IsLevelAtLeast r g⁻¹ := by
  intro a l h1 h2
  rw [inv_apply_eq_neg_of_isLevelAtLeast hg hgl a l h1 h2.le, hgl a l h1 h2, neg_zero]

theorem eq_one_of_isLevelAtLeast_of_le {R : Type u} [CommRing R] {r : ℕ} (hr : m ≤ r) {c : Matrix (Fin m) (Fin m) R}
    (hc : IsLowerUnitriangular c) (hl : IsLevelAtLeast r c) : c = 1 := by
  ext a l
  rcases lt_trichotomy a l with h | rfl | h
  · rw [hc.2 a l h, Matrix.one_apply_ne (ne_of_lt h)]
  · rw [hc.1, Matrix.one_apply_eq]
  · rw [hl a l h (by have := a.2; omega), Matrix.one_apply_ne (ne_of_gt h)]

theorem mul_mul_apply_of_subdiagonal_eq_zero {R : Type u} [CommRing R] {r : ℕ} {P N Q : Matrix (Fin m) (Fin m) R}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0)
    (hN : ∀ b k : Fin m, (b : ℕ) < k + r → N b k = 0) (a l : Fin m) :
    ((a : ℕ) < l + r → (P * N * Q) a l = 0) ∧
    ((a : ℕ) = l + r → (P * N * Q) a l = P a a * N a l * Q l l) := by
  have hPN : ∀ k : Fin m, ((a : ℕ) < k + r → (P * N) a k = 0) ∧
      ((a : ℕ) = k + r → (P * N) a k = P a a * N a k) := by
    intro k
    constructor
    · intro hk; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
      rcases lt_or_ge a b with hb | hb
      · rw [hP a b hb, zero_mul]
      · rw [hN b k (by have : (b : ℕ) ≤ a := hb; omega), mul_zero]
    · intro hk; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [hN b k (by have : (b : ℕ) < a := hb; omega), mul_zero]
        · rw [hP a b hb, zero_mul]
      · simp
  constructor
  · intro h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases lt_or_ge k l with hk | hk
    · rw [hQ k l hk, mul_zero]
    · rw [(hPN k).1 (by have : (l : ℕ) ≤ k := hk; omega), zero_mul]
  · intro h; rw [Matrix.mul_apply, Finset.sum_eq_single l, (hPN l).2 h]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hQ k l hk, mul_zero]
      · rw [(hPN k).1 (by have : (l : ℕ) < k := hk; omega), zero_mul]
    · simp

theorem isLevelAtLeast_conj_of_isLowerTriangular {R : Type u} [CommRing R] {r : ℕ} (hr : 1 ≤ r) {P c Q : Matrix (Fin m) (Fin m) R}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) (hPQ : P * Q = 1)
    (hc : IsLowerUnitriangular c) (hcl : IsLevelAtLeast r c) :
    IsLowerUnitriangular (P * c * Q) ∧ IsLevelAtLeast r (P * c * Q) ∧
      ∀ a l : Fin m, (a : ℕ) = l + r → (P * c * Q) a l = P a a * c a l * Q l l := by
  have hN : ∀ b k : Fin m, (b : ℕ) < k + r → (c - 1) b k = 0 := by
    intro b k hbk
    rcases lt_trichotomy b k with h | rfl | h
    · simp [hc.2 b k h, Matrix.one_apply_ne (ne_of_lt h)]
    · simp [hc.1]
    · simp [hcl b k h hbk, Matrix.one_apply_ne (ne_of_gt h)]
  have hdec : P * c * Q = 1 + P * (c - 1) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]; abel
  have key := mul_mul_apply_of_subdiagonal_eq_zero hP hQ hN
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, fun a l h1 h2 => ?_, fun a l h => ?_⟩
  · rw [hdec, Matrix.add_apply, (key a a).1 (by omega), Matrix.one_apply_eq, add_zero]
  · rw [hdec, Matrix.add_apply, (key a l).1 (by have : (a : ℕ) < l := hal; omega),
      Matrix.one_apply_ne (ne_of_lt hal), add_zero]
  · rw [hdec, Matrix.add_apply, (key a l).1 h2,
      Matrix.one_apply_ne (fun e => by rw [e] at h1; exact lt_irrefl _ h1), add_zero]
  · have hne : a ≠ l := fun e => by rw [e] at h; omega
    rw [hdec, Matrix.add_apply, (key a l).2 h, Matrix.one_apply_ne hne, zero_add,
      Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
