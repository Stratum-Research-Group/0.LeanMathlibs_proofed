import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.UniformizerPowValuation

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [DiscretelyValuedBaseSubfield vk]

open Classical in
noncomputable def order (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (c : k) : ℚ :=
  if h : c = 0 then 0 else
    ((Classical.choose (Classical.choose_spec (exists_pow_valuation_eq_uniformizer_zpow (vk := vk) c h)).2 : ℤ) : ℚ) / ((Classical.choose (exists_pow_valuation_eq_uniformizer_zpow (vk := vk) c h) : ℕ) : ℚ)

theorem exists_pow_eq_uniformizer_zpow_and_order_eq {c : k} (h : c ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ ∃ p : ℤ, vk c ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p ∧ order vk c = p / t := by
  classical
  unfold order; rw [dif_neg h]
  exact ⟨_, (Classical.choose_spec (exists_pow_valuation_eq_uniformizer_zpow (vk := vk) c h)).1, _,
    Classical.choose_spec (Classical.choose_spec (exists_pow_valuation_eq_uniformizer_zpow (vk := vk) c h)).2, rfl⟩

theorem valuation_le_iff_div_le_of_pow_eq {c c' : k} {t t' : ℕ} {p p' : ℤ} (ht : 0 < t) (ht' : 0 < t')
    (h : vk c ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p) (h' : vk c' ^ t' = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p') :
    vk c ≤ vk c' ↔ (p' : ℚ) / t' ≤ p / t := by
  have hϖ0 : 0 < vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff vk).mpr (DiscretelyValuedBaseSubfield.ne (vk := vk)))
  have hϖ1 : vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := DiscretelyValuedBaseSubfield.lt (vk := vk)
  rw [← pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ht.ne' ht'.ne' : t * t' ≠ 0)]
  have e1 : vk c ^ (t * t') = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (p * t') := by
    rw [pow_mul, h, ← zpow_natCast, ← zpow_mul]
  have e2 : vk c' ^ (t * t') = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (p' * t) := by
    rw [mul_comm t t', pow_mul, h', ← zpow_natCast, ← zpow_mul]
  rw [e1, e2, zpow_le_zpow_iff_right_of_lt_one₀ hϖ0 hϖ1,
    div_le_div_iff₀ (by exact_mod_cast ht') (by exact_mod_cast ht)]
  constructor
  · intro hh; exact_mod_cast hh
  · intro hh; exact_mod_cast hh

theorem order_eq_div_of_pow_eq {c : k} (hc : c ≠ 0) {t : ℕ} {p : ℤ} (ht : 0 < t) (h : vk c ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p) :
    order vk c = p / t := by
  obtain ⟨t0, ht0, p0, h0, he⟩ := exists_pow_eq_uniformizer_zpow_and_order_eq (vk := vk) hc
  rw [he]
  exact le_antisymm ((valuation_le_iff_div_le_of_pow_eq ht ht0 h h0).1 le_rfl) ((valuation_le_iff_div_le_of_pow_eq ht0 ht h0 h).1 le_rfl)

theorem valuation_le_iff_order_le {c c' : k} (hc : c ≠ 0) (hc' : c' ≠ 0) : vk c ≤ vk c' ↔ order vk c' ≤ order vk c := by
  obtain ⟨t, ht, p, h, he⟩ := exists_pow_eq_uniformizer_zpow_and_order_eq (vk := vk) hc
  obtain ⟨t', ht', p', h', he'⟩ := exists_pow_eq_uniformizer_zpow_and_order_eq (vk := vk) hc'
  rw [he, he']; exact valuation_le_iff_div_le_of_pow_eq ht ht' h h'

theorem order_one : order vk (1 : k) = 0 := by
  rw [order_eq_div_of_pow_eq one_ne_zero (t := 1) (p := 0) one_pos (by simp)]; simp

theorem valuation_le_one_iff_order_nonneg {c : k} (hc : c ≠ 0) : vk c ≤ 1 ↔ 0 ≤ order vk c := by
  have := valuation_le_iff_order_le (vk := vk) hc one_ne_zero
  rwa [map_one, order_one] at this

theorem order_mul {c c' : k} (hc : c ≠ 0) (hc' : c' ≠ 0) : order vk (c * c') = order vk c + order vk c' := by
  obtain ⟨t, ht, p, h, he⟩ := exists_pow_eq_uniformizer_zpow_and_order_eq (vk := vk) hc
  obtain ⟨t', ht', p', h', he'⟩ := exists_pow_eq_uniformizer_zpow_and_order_eq (vk := vk) hc'
  have hcc : vk (c * c') ^ (t * t') = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (p * t' + p' * t) := by
    have hϖ : vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (Valuation.ne_zero_iff vk).mpr (DiscretelyValuedBaseSubfield.ne (vk := vk))
    rw [map_mul, mul_pow, pow_mul, h, mul_comm t t', pow_mul, h', ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
      ← zpow_mul, ← zpow_add₀ hϖ]
  rw [order_eq_div_of_pow_eq (mul_ne_zero hc hc') (Nat.mul_pos ht ht') hcc, he, he']
  have : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have : (t' : ℚ) ≠ 0 := by exact_mod_cast ht'.ne'
  push_cast
  field_simp

theorem order_pow {c : k} (hc : c ≠ 0) (n : ℕ) : order vk (c ^ n) = n * order vk c := by
  induction n with
  | zero => simp [order_one]
  | succ n ih => rw [pow_succ, order_mul (pow_ne_zero _ hc) hc, ih]; push_cast; ring

theorem order_inv {c : k} (hc : c ≠ 0) : order vk c⁻¹ = - order vk c := by
  have h := order_mul (vk := vk) hc (inv_ne_zero hc)
  rw [mul_inv_cancel₀ hc, order_one] at h
  linarith

theorem order_zpow {c : k} (hc : c ≠ 0) (a : ℤ) : order vk (c ^ a) = a * order vk c := by
  rcases a with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, order_pow hc, Int.cast_natCast]
  · rw [zpow_negSucc, order_inv (pow_ne_zero _ hc), order_pow hc]
    push_cast; ring

theorem order_prod {ι : Type*} (s : Finset ι) (f : ι → k) (hf : ∀ i ∈ s, f i ≠ 0) :
    order vk (∏ i ∈ s, f i) = ∑ i ∈ s, order vk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [order_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      order_mul (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem exists_order_eq [IsAlgClosed k] (β : ℚ) : ∃ x : k, x ≠ 0 ∧ order vk x = β := by
  have hϖ := DiscretelyValuedBaseSubfield.ne (vk := vk)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (DiscretelyValuedBaseSubfield.ϖ₀ vk ^ β.num) β.pos
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow β.pos.ne'] at hx
    exact zpow_ne_zero _ hϖ hx.symm
  refine ⟨x, hx0, ?_⟩
  have h : vk x ^ β.den = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ β.num := by rw [← map_pow, hx, map_zpow₀]
  rw [order_eq_div_of_pow_eq hx0 β.pos h, Rat.num_div_den]

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
