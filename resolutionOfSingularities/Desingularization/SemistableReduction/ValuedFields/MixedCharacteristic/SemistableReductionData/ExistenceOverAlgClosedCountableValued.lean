import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.InverseOfNearOne
open scoped NNReal
open Matrix
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem exists_of_isAlgClosedNontrivialCountableValued (d : Fin n → K → K) (τ τ₂ : Fin n → K) (E δ : ℝ≥0) (a : K)
    (hτ1 : ∀ l, v (τ l) ≤ 1) (hτE : ∀ l, 1 ≤ E * v (τ l)) (hdτ : ∀ i l, d i (τ l) = if i = l then τ l else 0)
    (hsmall : δ * E * E < v a)
    (key : ∀ h, v h ≤ 1 → ∃ b : Fin n → K, (∀ j, v (b j) ≤ 1) ∧ ∀ i, v (a * d i h - ∑ j, b j * d i (τ₂ j)) ≤ δ * E) :
    ∃ C : Matrix (Fin n) (Fin n) K, (∀ j l, ∑ i, C j i * d i (τ₂ l) = if j = l then 1 else 0) ∧
      ∀ h, v h ≤ 1 → ∀ j, v (a * ∑ i, C j i * d i h) ≤ 1 := by
  have ha : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsmall; exact absurd hsmall (not_lt.2 zero_le)
  have hτ0 : ∀ l, τ l ≠ 0 := by
    intro l h0
    have := hτE l
    rw [h0, map_zero, mul_zero] at this
    exact absurd this (not_le.2 one_pos)
  have hlt : ∀ l, δ * E < v a * v (τ l) := by
    intro l
    have h1 : δ * E * E < v a * v (τ l) * E := by
      calc δ * E * E < v a := hsmall
        _ = v a * 1 := (mul_one _).symm
        _ ≤ v a * (E * v (τ l)) := by gcongr; exact hτE l
        _ = v a * v (τ l) * E := by ring
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hsm : ∀ (l : Fin n) (r : K), v r ≤ δ * E → v (r * (a * τ l)⁻¹) < 1 := by
    intro l r hr
    have hpos : 0 < v a * v (τ l) := lt_of_le_of_lt zero_le (hlt l)
    rw [map_mul, map_inv₀, map_mul, ← div_eq_mul_inv, div_lt_one hpos]
    exact lt_of_le_of_lt hr (hlt l)
  choose B hB1 hB2 using fun l => key (τ l) (hτ1 l)
  let A : Matrix (Fin n) (Fin n) K := fun i j => d i (τ₂ j)
  let Bm : Matrix (Fin n) (Fin n) K := fun j l => B l j
  let Dinv : Matrix (Fin n) (Fin n) K := diagonal (fun l => (a * τ l)⁻¹)
  have hM : ∀ i l, v ((A * Bm * Dinv) i l - (1 : Matrix (Fin n) (Fin n) K) i l) < 1 := by
    intro i l
    have e : (A * Bm * Dinv) i l - (1 : Matrix (Fin n) (Fin n) K) i l
        = - ((a * d i (τ l) - ∑ j, B l j * d i (τ₂ j)) * (a * τ l)⁻¹) := by
      rw [Matrix.mul_diagonal, Matrix.mul_apply, hdτ, Matrix.one_apply]
      have hne : a * τ l ≠ 0 := mul_ne_zero ha (hτ0 l)
      have hs : ∑ j, A i j * Bm j l = ∑ j, B l j * d i (τ₂ j) := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [hs]
      split_ifs with hil
      · rw [sub_mul, mul_inv_cancel₀ hne]; ring
      · rw [mul_zero, zero_sub]; ring
    rw [e, Valuation.map_neg]
    exact hsm l _ (hB2 l i)
  obtain ⟨U, hU, hU1⟩ := exists_inv_of_valuation_sub_one_lt v _ hM
  let C : Matrix (Fin n) (Fin n) K := Bm * Dinv * U
  have hAC : A * C = 1 := by
    change A * (Bm * Dinv * U) = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact hU
  have hCA : C * A = 1 := mul_eq_one_comm.1 hAC
  have hCA' : ∀ j l, ∑ i, C j i * d i (τ₂ l) = if j = l then 1 else 0 := by
    intro j l
    have := congrFun (congrFun hCA j) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have hC : ∀ j i r, v r ≤ δ * E → v (C j i * r) ≤ 1 := by
    intro j i r hr
    have e : C j i * r = ∑ l, B l j * (r * (a * τ l)⁻¹) * U l i := by
      change (Bm * Dinv * U) j i * r = _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_diagonal]; ring
    rw [e]
    apply Valuation.map_sum_le
    intro l _
    rw [map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hB1 l j) (hsm l r hr).le) (hU1 l i)
  refine ⟨C, hCA', ?_⟩
  intro h hh j
  obtain ⟨b, hb1, hb2⟩ := key h hh
  have e : a * ∑ i, C j i * d i h = b j + ∑ i, C j i * (a * d i h - ∑ l, b l * d i (τ₂ l)) := by
    have h1 : ∑ i, C j i * ∑ l, b l * d i (τ₂ l) = b j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ l, ∑ i, C j i * (b l * d i (τ₂ l)) = b l * (if j = l then 1 else 0) := by
        intro l
        rw [← hCA' j l, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      simp_rw [this]
      simp
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, h1, Finset.mul_sum]
    have : ∀ i, a * (C j i * d i h) = C j i * (a * d i h) := fun i => by ring
    simp_rw [this]
    ring
  rw [e]
  refine (v.map_add _ _).trans (max_le (hb1 j) ?_)
  apply Valuation.map_sum_le
  intro i _
  exact hC j i _ (hb2 i)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
