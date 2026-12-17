import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eq_of_isTermSystem_of_val_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {u v : Ω}
    (hu : u ∈ T) (hv : v ∈ T) (h : w (u - v) < w v) : u = v := by
  obtain ⟨h1, h0, hmul, hinv, hk⟩ := hT
  have hv0 : v ≠ 0 := fun e => h0 (e ▸ hv)
  have hwv : w v ≠ 0 := (Valuation.ne_zero_iff w).2 hv0
  have huv : w u = w v := Valuation.map_eq_of_sub_lt w h
  have hc : u * v⁻¹ ∈ T := hmul _ hu _ (hinv _ hv)
  have hwc : w (u * v⁻¹) = 1 := by rw [map_mul, map_inv₀, huv, mul_inv_cancel₀ hwv]
  have hcκ := hk _ hc hwc
  by_contra hne
  have hne' : u * v⁻¹ - 1 ≠ 0 := by
    intro e; exact hne ((mul_inv_eq_one₀ hv0).1 (sub_eq_zero.1 e))
  have h2 := (h1 _ (sub_mem hcκ (one_mem κ)) hne').1
  have e2 : u * v⁻¹ - 1 = (u - v) * v⁻¹ := by field_simp
  rw [e2, map_mul, map_inv₀, mul_inv_eq_one₀ hwv] at h2
  exact lt_irrefl _ (h2 ▸ h)

theorem one_mem_of_isTermSystem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) : (1 : Ω) ∈ T :=
  (hT.1 1 (one_mem κ) one_ne_zero).2

theorem pow_mem_of_isTermSystem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {t : Ω}
    (ht : t ∈ T) (n : ℕ) : t ^ n ∈ T := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_of_isTermSystem hT
  | succ n ih => rw [pow_succ]; exact hT.2.2.1 _ ih _ ht

def IsZeroOrTermOfValue (w : Valuation Ω ℝ≥0) (T : Set Ω) (v : ℝ≥0) (a : Ω) : Prop := a = 0 ∨ (a ∈ T ∧ w a = v)

theorem isZeroOrTermOfValue_add {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {v : ℝ≥0} {a b : Ω}
    (ha : IsZeroOrTermOfValue w T v a) (hb : IsZeroOrTermOfValue w T v b) : IsZeroOrTermOfValue w T v (a + b) := by
  rcases ha with rfl | ⟨ha, hwa⟩
  · rw [zero_add]; exact hb
  rcases hb with rfl | ⟨hb, hwb⟩
  · rw [add_zero]; exact Or.inr ⟨ha, hwa⟩
  obtain ⟨h1, h0, hmul, hinv, hk⟩ := hT
  have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
  have hwb0 : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have hc : a * b⁻¹ ∈ κ := hk _ (hmul _ ha _ (hinv _ hb))
    (by rw [map_mul, map_inv₀, hwa, ← hwb, mul_inv_cancel₀ hwb0])
  have hab : a + b = (a * b⁻¹ + 1) * b := by field_simp
  by_cases hc1 : a * b⁻¹ + 1 = 0
  · left; rw [hab, hc1, zero_mul]
  · right
    obtain ⟨hw1, hT1⟩ := h1 _ (add_mem hc (one_mem κ)) hc1
    rw [hab]; exact ⟨hmul _ hT1 _ hb, by rw [map_mul, hw1, one_mul, hwb]⟩

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem mem_henselization_of_val_sub_lt_one (hH : NewtonHenselPolynomial k Ω w) {F : IntermediateField k Ω} {y θ₀ : Ω}
    (hθ₀ : θ₀ ∈ Desingularization.henselization w F) (hθ₁ : w θ₀ ≤ 1) (hyθ : w (y - θ₀) < 1) (ha : y ^ p - y ∈ Desingularization.henselization w F)
    (ha1 : w (y ^ p - y) ≤ 1) : y ∈ Desingularization.henselization w F := by
  set a := y ^ p - y with ha_def
  set G : Polynomial Ω := X ^ p - X - C a with hG
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcoef : ∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1 := by
    intro i
    have m1 : (1 : Ω) ∈ HenselizationClosureDistance.henselization w F := (HenselizationClosureDistance.henselization w F).one_mem
    have m0 : (0 : Ω) ∈ HenselizationClosureDistance.henselization w F := (HenselizationClosureDistance.henselization w F).zero_mem
    have ma : a ∈ HenselizationClosureDistance.henselization w F := ha
    have e1 : (X ^ p : Polynomial Ω).coeff i ∈ HenselizationClosureDistance.henselization w F ∧ w ((X ^ p : Polynomial Ω).coeff i) ≤ 1 := by
      rw [coeff_X_pow]; split_ifs <;> simp [m1, m0]
    have e2 : (X : Polynomial Ω).coeff i ∈ HenselizationClosureDistance.henselization w F ∧ w ((X : Polynomial Ω).coeff i) ≤ 1 := by
      rw [coeff_X]; split_ifs <;> simp [m1, m0]
    have e3 : (C a).coeff i ∈ HenselizationClosureDistance.henselization w F ∧ w ((C a).coeff i) ≤ 1 := by
      rw [coeff_C]; split_ifs
      · exact ⟨ma, ha1⟩
      · simp [m0]
    rw [hG, coeff_sub, coeff_sub]
    exact ⟨(HenselizationClosureDistance.henselization w F).sub_mem ((HenselizationClosureDistance.henselization w F).sub_mem e1.1 e2.1) e3.1,
      Valuation.map_sub_le w (Valuation.map_sub_le w e1.2 e2.2) e3.2⟩
  have hd : ∀ θ, (derivative G).eval θ = -1 := by
    intro θ; simp [hG, derivative_X_pow, CharP.cast_eq_zero]
  have hev : ∀ θ, G.eval θ = θ ^ p - θ - a := by intro θ; simp [hG]
  have hwd : ∀ θ, w ((derivative G).eval θ) = 1 := by intro θ; rw [hd, Valuation.map_neg, map_one]
  have hlt : w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 := by
    rw [hwd, one_pow, hev]
    have e : θ₀ ^ p - θ₀ - a = (θ₀ - y) ^ p - (θ₀ - y) := by rw [sub_pow_char, ha_def]; ring
    have h1 : w (θ₀ - y) < 1 := by rw [Valuation.map_sub_swap]; exact hyθ
    rw [e]
    refine Valuation.map_sub_lt w ?_ h1
    rw [map_pow]; exact pow_lt_one₀ zero_le h1 hp0
  obtain ⟨θ, hθ, hGθ, hθθ₀, -⟩ := hH.1 F G θ₀ hcoef hθ₀ hθ₁ hlt
  rw [hwd] at hθθ₀
  have hθ1 : w θ ≤ 1 := by
    have : θ = (θ - θ₀) + θ₀ := by ring
    rw [this]; exact Valuation.map_add_le w hθθ₀.le hθ₁
  have hGy : G.eval y = 0 := by rw [hev, ha_def]; ring
  have hyθ' : w (y - θ) < w ((derivative G).eval θ) := by
    rw [hwd]
    have : y - θ = (y - θ₀) - (θ - θ₀) := by ring
    rw [this]; exact Valuation.map_sub_lt w hyθ hθθ₀
  have := hH.2 G θ y (fun i => (hcoef i).2) hθ1 hGθ hGy hyθ'
  rw [this]; exact hθ

end
end Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
