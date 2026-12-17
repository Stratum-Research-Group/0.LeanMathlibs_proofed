import Mathlib

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def dotProduct (a z : σ → ℚ) : ℚ := ∑ i, a i * z i

theorem dotProduct_update (a z : σ → ℚ) (v : σ) (y : ℚ) : dotProduct a (Function.update z v y) = dotProduct a z + a v * (y - z v) := by
  unfold dotProduct
  have h : ∑ i, a i * Function.update z v y i - ∑ i, a i * z i = a v * (y - z v) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
    · simp [mul_sub]
    · intro i _ hi; simp [Function.update_of_ne hi]
    · simp
  linarith

theorem dotProduct_sub_smul (a b z : σ → ℚ) (p q : ℚ) : dotProduct (p • b - q • a) z = p * dotProduct b z - q * dotProduct a z := by
  unfold dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

def fourierMotzkinStep (A : Finset (σ → ℚ)) (v : σ) : Finset (σ → ℚ) :=
  A.filter (fun a => a v = 0) ∪
    ((A.filter (fun a => 0 < a v)) ×ˢ (A.filter (fun b => b v < 0))).image (fun ab => ab.1 v • ab.2 - ab.2 v • ab.1)

theorem fourierMotzkinStep_apply_eq_zero (A : Finset (σ → ℚ)) (v : σ) : ∀ b ∈ fourierMotzkinStep A v, b v = 0 := by
  intro b hb
  rcases Finset.mem_union.1 hb with h | h
  · exact (Finset.mem_filter.1 h).2
  · obtain ⟨ab, -, rfl⟩ := Finset.mem_image.1 h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem dotProduct_update_of_eq_zero {b z : σ → ℚ} {v : σ} (hb : b v = 0) (y : ℚ) : dotProduct b (Function.update z v y) = dotProduct b z := by
  rw [dotProduct_update, hb, zero_mul, add_zero]

theorem exists_nonneg_dotProduct_update_iff_fourierMotzkinStep (A : Finset (σ → ℚ)) (v : σ) (z : σ → ℚ) :
    (∃ y : ℚ, ∀ a ∈ A, 0 ≤ dotProduct a (Function.update z v y)) ↔ ∀ b ∈ fourierMotzkinStep A v, 0 ≤ dotProduct b z := by
  classical
  constructor
  · rintro ⟨y, hy⟩ b hb
    rw [← dotProduct_update_of_eq_zero (fourierMotzkinStep_apply_eq_zero A v b hb) y]
    rcases Finset.mem_union.1 hb with h | h
    · exact hy b (Finset.mem_filter.1 h).1
    · obtain ⟨⟨a, b'⟩, hab, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha, hb'⟩ := Finset.mem_product.1 hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb'
      rw [dotProduct_sub_smul]
      have h1 := hy a ha1
      have h2 := hy b' hb1
      nlinarith
  · intro hB
    set P := A.filter (fun a => 0 < a v)
    set Nn := A.filter (fun b => b v < 0)
    set L : (σ → ℚ) → ℚ := fun a => -(dotProduct a (Function.update z v 0)) / a v
    set U : (σ → ℚ) → ℚ := fun b => dotProduct b (Function.update z v 0) / (-b v)
    have hval : ∀ a y, dotProduct a (Function.update z v y) = dotProduct a (Function.update z v 0) + a v * y := by
      intro a y
      have h1 := dotProduct_update a z v y
      have h2 := dotProduct_update a z v 0
      linarith
    have hpair : ∀ a ∈ P, ∀ b ∈ Nn, L a ≤ U b := by
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have hmem : a v • b - b v • a ∈ fourierMotzkinStep A v :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
      have h := hB _ hmem
      rw [← dotProduct_update_of_eq_zero (fourierMotzkinStep_apply_eq_zero A v _ hmem) 0, dotProduct_sub_smul] at h
      simp only [L, U]
      rw [div_le_div_iff₀ ha2 (by linarith)]
      nlinarith
    have hZ : ∀ a ∈ A, a v = 0 → 0 ≤ dotProduct a (Function.update z v 0) := by
      intro a ha h0
      rw [dotProduct_update_of_eq_zero h0]
      exact hB a (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h0⟩))
    have key : ∃ y : ℚ, (∀ a ∈ P, L a ≤ y) ∧ ∀ b ∈ Nn, y ≤ U b := by
      by_cases hP : P.Nonempty
      · exact ⟨P.sup' hP L, fun a ha => Finset.le_sup' L ha,
          fun b hb => Finset.sup'_le hP L fun a ha => hpair a ha b hb⟩
      · by_cases hN : Nn.Nonempty
        · exact ⟨Nn.inf' hN U, fun a ha => absurd ⟨a, ha⟩ hP, fun b hb => Finset.inf'_le U hb⟩
        · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ hP, fun b hb => absurd ⟨b, hb⟩ hN⟩
    obtain ⟨y, hyL, hyU⟩ := key
    refine ⟨y, fun a ha => ?_⟩
    rw [hval]
    rcases lt_trichotomy (a v) 0 with hneg | h0 | hpos
    · have h := hyU a (Finset.mem_filter.2 ⟨ha, hneg⟩)
      simp only [U] at h
      rw [le_div_iff₀ (by linarith)] at h
      nlinarith
    · rw [h0, zero_mul, add_zero]; exact hZ a ha h0
    · have h := hyL a (Finset.mem_filter.2 ⟨ha, hpos⟩)
      simp only [L] at h
      rw [div_le_iff₀ hpos] at h
      nlinarith

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
