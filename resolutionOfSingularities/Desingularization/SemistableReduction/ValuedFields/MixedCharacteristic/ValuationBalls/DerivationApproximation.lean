import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.IteratedOperator
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ : tiltIntegers p w}

theorem exists_approx {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) (N : ℕ) : ∃ a : level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w := by
  obtain ⟨a, ha, h⟩ := hz N
  exact ⟨⟨a, ha⟩, h⟩

theorem Tower.derivation_add (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {x y : tiltIntegers p w} (hx : x ∈ valuationBound L τb)
    (hy : y ∈ valuationBound L τb) : degree d i γ (x + y) = degree d i γ x + degree d i γ y := by
  refine T.derivation_eq G i ((valuationBound L τb).add_mem hx hy) fun N => ?_
  obtain ⟨a, ha⟩ := exists_approx hx N
  obtain ⟨b, hb⟩ := exists_approx hy N
  refine ⟨a + b, half_add ha hb, ?_⟩
  rw [operatorAt_add]
  exact half_add (T.derivation_spec G i hx N a ha) (T.derivation_spec G i hy N b hb)

theorem Tower.derivation_mul (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {x y : tiltIntegers p w} (hx : x ∈ valuationBound L τb)
    (hy : y ∈ valuationBound L τb) : degree d i γ (x * y) = x * degree d i γ y + y * degree d i γ x := by
  refine T.derivation_eq G i ((valuationBound L τb).mul_mem hx hy) fun N => ?_
  obtain ⟨a, ha⟩ := exists_approx hx N
  obtain ⟨b, hb⟩ := exists_approx hy N
  refine ⟨a * b, half_mul ha hb, ?_⟩
  rw [operatorAt_mul]
  exact half_add (half_mul ha (T.derivation_spec G i hy N b hb)) (half_mul hb (T.derivation_spec G i hx N a ha))

theorem Tower.derivation_const (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {c : tiltIntegers p w} (hc : c ∈ constantBound p w k) :
    degree d i γ c = 0 := by
  refine T.derivation_eq G i (openBall_le_closedBall _ hc) fun N => ?_
  obtain ⟨a, ha, h⟩ := hc N
  obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 ha
  refine ⟨algebraMap k (level L τb N) c', h, ?_⟩
  rw [iteratedOperator, Derivation.map_algebraMap]
  simp

theorem Tower.derivation_generator (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i j : Fin n) :
    degree d i γ (τb j) = if i = j then γ * τb j else 0 := by
  have hτ : τb j ∈ valuationBound L τb := fun N => ⟨tauPow τb N j, T.generatorAt_mem N j, by simp [tauPow]⟩
  refine T.derivation_eq G i hτ fun N => ?_
  refine ⟨⟨tauPow τb N j, T.generatorAt_mem N j⟩, by simp [tauPow], ?_⟩
  rw [iteratedOperator, (T.frame N).dual i j ⟨tauPow τb N j, T.generatorAt_mem N j⟩ rfl]
  split_ifs with h
  · rw [root_mul]; simp [tauPow]
  · simp

theorem Tower.derivation_norm_le (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    tiltValuation p w (degree d i γ z) ≤ tiltValuation p w γ * E * tiltValuation p w z := by
  by_cases h0 : degree d i γ z = 0
  · rw [h0, map_zero]; exact zero_le
  obtain ⟨N, hN⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w) (pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 h0))
  have h1 : tiltToQuotient p w < w (pthRoot N (degree d i γ z) : Ω) := (radius_lt_valuation_root_iff N _).2 hN
  obtain ⟨a, ha⟩ := exists_approx hz N
  have h2 := T.derivation_spec G i hz N a ha
  have h3 : w (iteratedOperator d i γ N a) = w (pthRoot N (degree d i γ z) : Ω) := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt h2 h1
  have h4 : tiltToQuotient p w < w (a : Ω) := lt_of_lt_of_le (h3 ▸ h1) (T.operatorAt_le G i N a)
  have h5 : w (pthRoot N z : Ω) = w (a : Ω) := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt ha h4)
  have h6 : w (pthRoot N (degree d i γ z) : Ω) ≤ w (pthRoot N γ : Ω) * Es N * w (pthRoot N z : Ω) := by
    rw [← h3, iteratedOperator, map_mul, h5, mul_assoc]
    gcongr
    exact (T.frame N).bound i a
  have h7 := pow_le_pow_left₀ zero_le h6 (p ^ N)
  rwa [mul_pow, mul_pow, valuation_root_pow, valuation_root_pow, valuation_root_pow, T.ramificationIndex_pow] at h7

theorem Tower.exists_coefficient_of_mem [IsAlgClosed k] (T : Tower L τb E Es d) (c : k) (hc : w (algebraMap k Ω c) * E ≤ 1) :
    ∃ γ : tiltIntegers p w, IsGammaBounded k Es γ ∧ untilt p w γ = algebraMap k Ω c ∧ γ ∈ constantBound p w k := by
  have hE : 1 ≤ E := T.E0 ▸ T.one_le_ramificationIndex 0
  have hc1 : w (algebraMap k Ω c) ≤ 1 := le_trans (le_mul_of_one_le_right zero_le hE) hc
  obtain ⟨γ, h1, h2⟩ := exists_flat_const (p := p) (w := w) c hc1
  refine ⟨γ, ⟨h2, fun N => ?_⟩, h1, const_mem_openBall h2⟩
  have key : (w (pthRoot N γ : Ω) * Es N) ^ p ^ N ≤ 1 := by
    rw [mul_pow, valuation_root_pow, T.ramificationIndex_pow, ← valuation_untilt, h1]; exact hc
  exact (pow_le_one_iff_of_nonneg zero_le (p_pow_ne_zero N)).1 key

theorem Tower.exists_coefficient [IsAlgClosed k] (T : Tower L τb E Es d) :
    ∃ γ : tiltIntegers p w, IsGammaBounded k Es γ ∧ γ ≠ 0 ∧ γ ∈ constantBound p w k := by
  have hE : 1 ≤ E := T.E0 ▸ T.one_le_ramificationIndex 0
  have hE0 : 0 < E := lt_of_lt_of_le one_pos hE
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hE0) (MixedCharValuedField.wp_lt (p := p) (w := w))
  have hw : w (algebraMap k Ω ((p : k) ^ m)) = w (p : Ω) ^ m := by rw [map_pow, map_natCast, map_pow]
  obtain ⟨γ, h1, h2, h3⟩ := T.exists_coefficient_of_mem ((p : k) ^ m) (by
    rw [hw]
    calc w (p : Ω) ^ m * E ≤ E⁻¹ * E := by gcongr
      _ = 1 := inv_mul_cancel₀ hE0.ne')
  refine ⟨γ, h1, ?_, h3⟩
  rintro rfl
  rw [untilt_zero] at h2
  have h4 := congrArg w h2
  rw [map_zero, hw] at h4
  exact pow_ne_zero m (MixedCharValuedField.wp_ne (p := p) (w := w)) h4.symm

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
