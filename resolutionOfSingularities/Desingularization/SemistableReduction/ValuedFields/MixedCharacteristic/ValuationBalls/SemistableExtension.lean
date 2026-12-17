import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.MonomialReduction
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem exists_limit_of_geometric_bound (s : ℕ → tiltIntegers p w) {r : ℝ≥0} (r0 : 0 < r) (r1 : r < 1)
    (h : ∀ M, tiltValuation p w (s (M + 1) - s M) ≤ r ^ M) : ∃ b, ∀ M, tiltValuation p w (s M - b) ≤ r ^ M := by
  have h1 : ∀ M j, tiltValuation p w (s (M + j) - s M) ≤ r ^ M := by
    intro M j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsplit : s (M + (j + 1)) - s M = (s (M + j + 1) - s (M + j)) + (s (M + j) - s M) := by
        rw [← add_assoc]; ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans
        (max_le ((h _).trans (pow_le_pow_of_le_one zero_le r1.le (Nat.le_add_right M j))) ih)
  obtain ⟨b, hb⟩ := isComplete_valuation (p := p) (w := w) s (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε r1
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsplit : s (N + i) - s (N + j) = (s (N + i) - s N) - (s (N + j) - s N) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le (h1 N i) (h1 N j))) hN)
  refine ⟨b, fun M => ?_⟩
  obtain ⟨N, hN⟩ := hb (r ^ M) (pow_pos r0 M)
  have e1 := hN (M + N) (Nat.le_add_left _ _)
  have hsplit : s M - b = (s (M + N) - b) - (s (M + N) - s M) := by ring
  rw [hsplit]
  exact (Valuation.map_sub _ _ _).trans (max_le e1.le (h1 M N))

theorem root_mem_boundedSubring_of_const (F : IntermediateField k Ω) {z : tiltIntegers p w} (hz : z ∈ valuationBoundTower p w (fun _ => F)) (M : ℕ) :
    tiltPthRoot M z ∈ valuationBoundTower p w (fun _ => F) := fun N => by rw [root_rootComponent]; exact hz (N + M)

variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem exists_expansion {γ δ : tiltIntegers p w} (hδV : δ ∈ valuationBound L τb) (hδ0 : δ ≠ 0) (hδ1 : tiltValuation p w δ < 1)
    (step : ∀ z ∈ valuationBound L τb, ∃ u : (Fin n → Fin p) → tiltIntegers p w, (∀ a, u a ∈ valuationBound L τb) ∧ ∃ z₁ ∈ valuationBound L τb,
      γ ^ p * z = ∑ a, u a ^ p * monomialIntegral τb a + γ ^ p * δ ^ p * z₁) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    ∃ S : (Fin n → Fin p) → tiltIntegers p w, (∀ a, S a ∈ valuationBound L τb) ∧ γ ^ p * z = ∑ a, S a ^ p * monomialIntegral τb a := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have step' : ∀ z : valuationBound L τb, ∃ (u : (Fin n → Fin p) → valuationBound L τb) (z₁ : valuationBound L τb),
      γ ^ p * (z : tiltIntegers p w) = ∑ a, (u a : tiltIntegers p w) ^ p * monomialIntegral τb a + γ ^ p * δ ^ p * (z₁ : tiltIntegers p w) := by
    intro z
    obtain ⟨u, hu, z₁, hz₁, h⟩ := step z z.2
    exact ⟨fun a => ⟨u a, hu a⟩, ⟨z₁, hz₁⟩, h⟩
  choose U Z hUZ using step'
  let zs : ℕ → valuationBound L τb := fun m => Z^[m] ⟨z, hz⟩
  have hzs : ∀ m, zs (m + 1) = Z (zs m) := fun m => Function.iterate_succ_apply' Z m _
  let s : (Fin n → Fin p) → ℕ → tiltIntegers p w := fun a M => ∑ m ∈ Finset.range M, δ ^ m * (U (zs m) a : tiltIntegers p w)
  have hsV : ∀ a M, s a M ∈ valuationBound L τb := fun a M => sum_mem fun m _ => mul_mem (pow_mem hδV m) (U (zs m) a).2
  have hss : ∀ a M, s a (M + 1) = s a M + δ ^ M * (U (zs M) a : tiltIntegers p w) := fun a M => Finset.sum_range_succ _ _
  have claim : ∀ M, γ ^ p * z = ∑ a, s a M ^ p * monomialIntegral τb a + γ ^ p * δ ^ (p * M) * (zs M : tiltIntegers p w) := by
    intro M
    induction M with
    | zero => simp [s, zs, zero_pow hp0]
    | succ M ih =>
      have e : ∀ a, s a (M + 1) ^ p = s a M ^ p + δ ^ (p * M) * (U (zs M) a : tiltIntegers p w) ^ p := fun a => by
        rw [hss, add_pow_char, mul_pow, ← pow_mul, mul_comm M p]
      have e2 : ∑ a, δ ^ (p * M) * (U (zs M) a : tiltIntegers p w) ^ p * monomialIntegral τb a =
          δ ^ (p * M) * ∑ a, (U (zs M) a : tiltIntegers p w) ^ p * monomialIntegral τb a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [ih]
      simp_rw [e, add_mul]
      rw [Finset.sum_add_distrib, e2, hzs, mul_add p M 1, mul_one, pow_add]
      linear_combination (δ ^ (p * M)) * hUZ (zs M)
  set r := tiltValuation p w δ with hr
  have r0 : 0 < r := pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 hδ0)
  have hlim : ∀ a, ∃ b, ∀ M, tiltValuation p w (s a M - b) ≤ r ^ M := fun a =>
    exists_limit_of_geometric_bound (s a) r0 hδ1 fun M => by
      rw [hss, add_sub_cancel_left, map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le (tiltValuation_le_one _)
  choose S hS using hlim
  have hSV : ∀ a, S a ∈ valuationBound L τb := fun a => isClosed_closedBall _ _ fun ε hε => by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hδ1
    exact ⟨s a M, hsV a M, by rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt (hS a M) hM⟩
  refine ⟨S, hSV, ?_⟩
  have hrp : ∀ M, r ^ (p * M) ≤ r ^ M := fun M =>
    pow_le_pow_of_le_one zero_le hδ1.le (Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hp0))
  have key : ∀ M, tiltValuation p w (γ ^ p * z - ∑ a, S a ^ p * monomialIntegral τb a) ≤ r ^ M := by
    intro M
    have e : γ ^ p * z - ∑ a, S a ^ p * monomialIntegral τb a =
        ∑ a, (s a M - S a) ^ p * monomialIntegral τb a + γ ^ p * δ ^ (p * M) * (zs M : tiltIntegers p w) := by
      rw [claim M]
      simp_rw [sub_pow_char, sub_mul]
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le (Valuation.map_sum_le _ fun a _ => ?_) ?_)
    · rw [map_mul, map_pow]
      refine (mul_le_of_le_one_right zero_le (tiltValuation_le_one _)).trans ?_
      refine (pow_le_pow_left₀ zero_le (hS a M) p).trans ?_
      rw [← pow_mul, mul_comm M p]; exact hrp M
    · rw [map_mul, map_mul, map_pow, map_pow]
      refine (mul_le_of_le_one_right zero_le (tiltValuation_le_one _)).trans ?_
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (tiltValuation_le_one _))).trans (hrp M)
  rw [← sub_eq_zero, ← tiltValuation_eq_zero]
  by_contra hne
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hδ1
  exact absurd (key M) (not_le.2 hM)

theorem Tower.exists_expansion [IsAlgClosed k] (T : Tower L τb E Es d) : ∃ γ ∈ constantBound p w k, γ ≠ 0 ∧ ∀ z ∈ valuationBound L τb,
    ∃ S : (Fin n → Fin p) → tiltIntegers p w, (∀ a, S a ∈ valuationBound L τb) ∧ γ ^ p * z = ∑ a, S a ^ p * monomialIntegral τb a := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨ϖc, -, -, -, hϖC, hϖ⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
  have hE : 1 ≤ E := T.E0 ▸ T.one_le_ramificationIndex 0
  have hX : 0 < E ^ linearConstant p n := pow_pos (lt_of_lt_of_le one_pos hE) _
  have hdense : Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.HasDenseValueGroup k w := Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.valuation_denseRange (t := (p : k))
    (by rw [map_natCast]; exact norm_p_pos p) (by rw [map_natCast]; exact MixedCharValuedField.wp_lt)
  have hwin : tiltToQuotient p w < 1 / E ^ linearConstant p n := by
    rw [lt_div_iff₀ hX, mul_comm]
    refine lt_of_le_of_lt ?_ T.small
    gcongr
    exact Nat.le_succ _
  obtain ⟨c', -, h1, h2⟩ := hdense _ _ sqrtNormP_pos hwin ((div_le_one₀ hX).2 (one_le_pow₀ hE))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq c' (Nat.pos_of_ne_zero hp0)
  have hcp : w (algebraMap k Ω c) ^ p = w (algebraMap k Ω c') := by rw [← map_pow, ← map_pow, hc]
  have hcX : w (algebraMap k Ω c) ^ p * E ^ linearConstant p n ≤ 1 := by rw [hcp]; exact ((lt_div_iff₀ hX).1 h2).le
  have hc1 : w (algebraMap k Ω c) ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg zero_le hp0).1 ?_
    exact le_trans (le_mul_of_one_le_right zero_le (one_le_pow₀ hE)) hcX
  obtain ⟨γ, hγ, hγc⟩ := exists_flat_const (p := p) (w := w) c hc1
  have hγC : γ ∈ constantBound p w k := const_mem_openBall hγc
  have hγv : tiltValuation p w (γ ^ p) = w (algebraMap k Ω c') := by rw [map_pow, ← valuation_untilt, hγ, hcp]
  have hγ0 : γ ≠ 0 := fun h => by
    rw [h, zero_pow hp0, map_zero] at hγv
    rw [← hγv] at h1
    exact absurd h1 (not_lt.2 zero_le)
  obtain ⟨δ', hδ'⟩ := dvd_of_valuation_le (x := ϖc) (y := γ ^ p) (by rw [hϖ, hγv]; exact h1.le)
  have hδ'C : δ' ∈ constantBound p w k := by
    rw [mem_openBall_iff]
    have hio : inclusionMap p w δ' = inclusionMap p w ϖc / inclusionMap p w (γ ^ p) := by
      rw [hδ', map_mul, mul_div_cancel_left₀ _ (inclusion_ne_zero (pow_ne_zero p hγ0))]
    change inclusionMap p w δ' ∈ _
    rw [hio]
    exact div_mem ((mem_openBall_iff ϖc).1 hϖC) ((mem_openBall_iff _).1 (pow_mem hγC p))
  have hδp : tiltPthRoot 1 δ' ^ p = δ' := by simpa using rootComponent_pow 1 δ'
  have hδC : tiltPthRoot 1 δ' ∈ constantBound p w k := root_mem_boundedSubring_of_const _ hδ'C 1
  have hδ0 : tiltPthRoot 1 δ' ≠ 0 := fun h => by
    rw [h, zero_pow hp0] at hδp
    rw [← hδp, mul_zero] at hδ'
    rw [hδ', map_zero] at hϖ
    exact sqrtNormP_pos.ne hϖ
  have hδ1 : tiltValuation p w (tiltPthRoot 1 δ') < 1 := by
    by_contra h
    have e1 : tiltValuation p w (tiltPthRoot 1 δ') = 1 := le_antisymm (tiltValuation_le_one _) (not_lt.1 h)
    have e2 : tiltValuation p w δ' = 1 := by rw [← hδp, map_pow, e1, one_pow]
    rw [hδ', map_mul, e2, mul_one, hγv] at hϖ
    exact h1.ne hϖ.symm
  refine ⟨γ, hγC, hγ0, fun z hz => ?_⟩
  refine Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower.exists_expansion (openBall_le_closedBall _ hδC) hδ0 hδ1 (fun z hz => ?_) hz
  obtain ⟨u, hu, z₁, hz₁, h⟩ := T.exists_succ hγ (openBall_le_closedBall _ hγC) hcX (openBall_le_closedBall _ hϖC) hϖ hz
  exact ⟨u, hu, z₁, hz₁, by rw [h, hδp, ← hδ']⟩

theorem Tower.adjoin_eq_top [IsAlgClosed k] (T : Tower L τb E Es d) {z : tiltMaximalIdeal p w} (hz : z ∈ lattice L τb) :
    ∃ c : (Fin n → Fin p) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) ∧ z = ∑ a, c a ^ p * monomialBound τb 0 a := by
  obtain ⟨ϖc, -, -, -, hϖC, hϖ⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
  have hϖV : ϖc ∈ valuationBound L τb := openBall_le_closedBall _ hϖC
  have hϖ0 : ϖc ≠ 0 := fun h => by rw [h, map_zero] at hϖ; exact sqrtNormP_pos.ne hϖ
  obtain ⟨γ, hγC, hγ0, hex⟩ := T.exists_expansion
  obtain ⟨z', hz', j, rfl⟩ := T.exists_denominator hϖV hϖ0 (by rw [hϖ]; exact sqrtNormP_lt_one) hz
  obtain ⟨S, hSV, hS⟩ := hex (z' * ϖc ^ (j * (p - 1))) (mul_mem hz' (pow_mem hϖV _))
  have hG : inclusionMap p w γ ≠ 0 := inclusion_ne_zero hγ0
  have hP : inclusionMap p w ϖc ≠ 0 := inclusion_ne_zero hϖ0
  refine ⟨fun a => inclusionMap p w (S a) / (inclusionMap p w γ * inclusionMap p w ϖc ^ j), fun a =>
    div_mem (inclusion_mem_lattice (hSV a)) (mul_mem (inclusion_mem_lattice (openBall_le_closedBall _ hγC)) (pow_mem (inclusion_mem_lattice hϖV) j)), ?_⟩
  have e : ∑ a, (inclusionMap p w (S a) / (inclusionMap p w γ * inclusionMap p w ϖc ^ j)) ^ p * monomialBound τb 0 a =
      inclusionMap p w (∑ a, S a ^ p * monomialIntegral τb a) / (inclusionMap p w γ * inclusionMap p w ϖc ^ j) ^ p := by
    rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_pow, map_monomial, div_pow, div_mul_eq_mul_div]
  have hpj : j + j * (p - 1) = j * p := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
    calc j + j * (p - 1) = j * (p - 1 + 1) := by ring
      _ = j * p := by rw [hp1]
  have hYX : inclusionMap p w ϖc ^ j * inclusionMap p w ϖc ^ (j * (p - 1)) = (inclusionMap p w ϖc ^ j) ^ p := by
    rw [← pow_add, hpj, pow_mul]
  rw [e, ← hS, map_mul, map_pow, map_mul, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero p hG), ← hYX,
    mul_div_mul_right _ _ (pow_ne_zero _ hP)]

theorem exists_semistable_extension [IsAlgClosed k] (T : Tower L τb E Es d) : DerivationBasis L τb E := by
  obtain ⟨ϖc, -, -, -, hϖC, hϖ⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
  have hϖ0 : ϖc ≠ 0 := fun h => by rw [h, map_zero] at hϖ; exact sqrtNormP_pos.ne hϖ
  obtain ⟨γ, G, hγ0, -⟩ := T.exists_coefficient
  have H : DerivationData L τb E Es d γ ϖc := ⟨T, G, hγ0, hϖC, hϖ0, by rw [hϖ]; exact sqrtNormP_lt_one⟩
  refine ⟨⟨H.linearTerm, H.derivation, fun i => rfl, fun i j => ?_, fun i g => H.fieldDerivation_norm_le i g.2⟩, fun z hz => T.adjoin_eq_top hz, H.linearIndependent⟩
  rw [H.derivation_generator]
  split_ifs <;> simp

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
