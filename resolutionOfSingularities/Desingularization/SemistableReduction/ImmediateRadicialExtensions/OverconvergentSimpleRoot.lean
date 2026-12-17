import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Overconvergent

open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {σ : Type*}

lemma mul_lt_of_eq_div_two_mul {W t m : ℝ≥0} (hW : 0 < W) (hm : 0 < m) (ht : t = m / (2 * W)) : W * t < m := by
  rw [ht, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have : m * (2 * W) = 2 * (W * m) := by ring
  rw [this]; exact lt_two_mul_self (by positivity)

theorem isOverconvergent_of_simple_root [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : IsConvergentTaylorMap (k := k) v ψ Λ)
    (Q : Polynomial K) (y : K) (hQ : Q.eval y = 0) (hQ' : Q.derivative.eval y ≠ 0)
    (hc : ∀ i, IsOverconvergent v ψ Λ (Q.coeff i)) : IsOverconvergent v ψ Λ y := by
  classical
  have hΛ := hG.pos
  set P := Q.map ψ with hP
  set f := ψ y with hfdef
  set Δ := Q.derivative.eval y with hΔ
  have hf : P.eval f = 0 := by rw [hP, Polynomial.eval_map, Polynomial.eval₂_hom, hQ, map_zero]
  have hPd : P.derivative.eval f = ψ Δ := by
    rw [hP, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  obtain ⟨ρ'', hρ'', M, hM0⟩ := exists_radius_weightedCoeffsBounded_of_isOverconvergent (Finset.range (Q.natDegree + 1)) (fun i => Q.coeff i)
    (fun i _ => hc i)
  have hM : ∀ i, WeightedCoeffsBounded v ρ'' M (P.coeff i) := by
    intro i; rw [hP, Polynomial.coeff_map]
    by_cases hi : i ≤ Q.natDegree
    · exact hM0 i (Finset.mem_range.2 (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact weightedCoeffsBounded_zero _ _
  have h0'' : 0 < ρ'' := hΛ.trans hρ''
  have hMΛ : ∀ i, WeightedCoeffsBounded v Λ M (P.coeff i) := fun i => weightedCoeffsBounded_of_radius_le (hM i) hρ''.le
  have hMd : ∀ i, WeightedCoeffsBounded v ρ'' M (P.derivative.coeff i) := weightedCoeffsBounded_derivative_coeff h0'' P hM
  have hMdΛ : ∀ i, WeightedCoeffsBounded v Λ M (P.derivative.coeff i) := fun i => weightedCoeffsBounded_of_radius_le (hMd i) hρ''.le
  set RΛ : ℝ≥0 := max (v y) 1 with hRΛdef
  have hRΛ : 1 ≤ RΛ := le_max_right _ _
  have hfΛ : WeightedCoeffsBounded v Λ RΛ f := weightedCoeffsBounded_mono (weightedCoeffsBounded_map_of_isConvergentTaylorMap ψ hG y) (le_max_left _ _)
  set R0 : ℝ≥0 := 2 * RΛ with hR0def
  have hR0 : RΛ < R0 := lt_two_mul_self (lt_of_lt_of_le one_pos hRΛ)
  have hR01 : 1 ≤ R0 := hRΛ.trans hR0.le
  have hvΔ : 0 < v Δ := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hQ'
  set L : ℝ≥0 := M * R0 ^ P.natDegree with hLdef
  set δ : ℝ≥0 := v Δ / (L + v Δ + 1) with hδdef
  set ε : ℝ≥0 := v Δ * δ with hεdef
  have hD : 0 < L + v Δ + 1 := by positivity
  have hδpos : 0 < δ := div_pos hvΔ hD
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one hD]; exact le_trans le_add_self le_self_add
  have hL : L * δ ≤ v Δ := by
    rw [hδdef, ← mul_div_assoc, div_le_iff₀ hD, mul_comm L]
    exact mul_le_mul_of_nonneg_left (le_trans le_self_add le_self_add) (zero_le)
  have hεpos : 0 < ε := mul_pos hvΔ hδpos
  obtain ⟨aΔ, haΔ, hBaΔ⟩ := exists_lt_weightedCoeffsBounded_map_sub_C ψ hG hQ'
  set W : ℝ≥0 := M * RΛ ^ P.natDegree + M * RΛ ^ P.derivative.natDegree + 1 with hWdef
  have hW : 0 < W := by positivity
  have hW1 : M * RΛ ^ P.natDegree ≤ W := le_add_right (le_add_right le_rfl)
  have hW2 : M * RΛ ^ P.derivative.natDegree ≤ W := le_add_right le_add_self
  set m : ℝ≥0 := min ε (v Δ) with hmdef
  have hm : 0 < m := lt_min hεpos hvΔ
  set t0 : ℝ≥0 := m / (2 * W) with ht0def
  have ht0 : 0 < t0 := by positivity
  have hWt := mul_lt_of_eq_div_two_mul hW hm ht0def
  obtain ⟨N, hN⟩ := hG.tail y t0 ht0
  set x := truncate (N + 1) f with hxdef
  have hxf : WeightedCoeffsBounded v Λ t0 (x - f) := by
    rw [← neg_sub]; exact weightedCoeffsBounded_neg (weightedCoeffsBounded_sub_truncate N hN)
  have hxΛ : WeightedCoeffsBounded v Λ RΛ x := weightedCoeffsBounded_truncate hfΛ _
  set Rx : ℝ≥0 := max (RΛ * (ρ'' / Λ) ^ N) 1 with hRxdef
  have hx'' : WeightedCoeffsBounded v ρ'' Rx x := weightedCoeffsBounded_mono (weightedCoeffsBounded_truncate_of_radius_le hΛ hρ''.le hfΛ N) (le_max_left _ _)
  have hE1 : WeightedCoeffsBounded v Λ (M * RΛ ^ P.natDegree * t0) (P.eval x) := by
    have := weightedCoeffsBounded_eval_sub_eval hΛ P hMΛ hxΛ hfΛ hxf hRΛ; rwa [hf, sub_zero] at this
  have hE1' : M * RΛ ^ P.natDegree * t0 < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hW1 (zero_le)) (lt_of_lt_of_le hWt (min_le_left _ _))
  obtain ⟨Λ1, h1a, h1b, h1⟩ := exists_radius_gt_weightedCoeffsBounded hΛ hρ'' (weightedCoeffsBounded_eval h0'' P hM hx'' (le_max_right _ _)) hE1 hE1'
  have hE2 : WeightedCoeffsBounded v Λ (max (M * RΛ ^ P.derivative.natDegree * t0) aΔ)
      (P.derivative.eval x - MvPowerSeries.C Δ) := by
    have e : P.derivative.eval x - MvPowerSeries.C Δ =
        (P.derivative.eval x - P.derivative.eval f) + (ψ Δ - MvPowerSeries.C Δ) := by rw [hPd]; ring
    rw [e]
    exact weightedCoeffsBounded_add (weightedCoeffsBounded_mono (weightedCoeffsBounded_eval_sub_eval hΛ _ hMdΛ hxΛ hfΛ hxf hRΛ) (le_max_left _ _))
      (weightedCoeffsBounded_mono hBaΔ (le_max_right _ _))
  have hE2' : max (M * RΛ ^ P.derivative.natDegree * t0) aΔ < v Δ :=
    max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hW2 (zero_le))
      (lt_of_lt_of_le hWt (min_le_right _ _))) haΔ
  have hB2'' : WeightedCoeffsBounded v ρ'' (max (M * Rx ^ P.derivative.natDegree) (v Δ))
      (P.derivative.eval x - MvPowerSeries.C Δ) :=
    weightedCoeffsBounded_sub (weightedCoeffsBounded_mono (weightedCoeffsBounded_eval h0'' _ hMd hx'' (le_max_right _ _)) (le_max_left _ _))
      (weightedCoeffsBounded_mono (weightedCoeffsBounded_C ρ'' Δ) (le_max_right _ _))
  obtain ⟨Λ2, h2a, h2b, h2⟩ := exists_radius_gt_weightedCoeffsBounded hΛ hρ'' hB2'' hE2 hE2'
  obtain ⟨Λ3, h3a, h3b, h3⟩ := exists_radius_gt_weightedCoeffsBounded hΛ hρ'' hx'' hxΛ hR0
  set Λ' := min Λ1 (min Λ2 Λ3) with hΛ'def
  have hΛ' : Λ < Λ' := lt_min h1a (lt_min h2a h3a)
  have hΛ'1 : Λ' ≤ Λ1 := min_le_left _ _
  have hΛ'2 : Λ' ≤ Λ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hΛ'3 : Λ' ≤ Λ3 := (min_le_right _ _).trans (min_le_right _ _)
  have hΛ'ρ : Λ' ≤ ρ'' := hΛ'1.trans h1b
  have hcomp : (MvPowerSeries.constantCoeff).comp ψ = RingHom.id K := RingHom.ext hG.const
  have hΔdef : MvPowerSeries.constantCoeff (P.derivative.eval x) = Δ := by
    rw [constantCoeff_eval, hxdef, constantCoeff_truncate (by omega), hfdef, hG.const, hP,
      Polynomial.derivative_map, Polynomial.map_map, hcomp, Polynomial.map_id]
  have key := coeff_mul_pow_degree_le_of_eval_eq_zero (hΛ.trans hΛ') P f hf N Δ hΔdef hQ' (weightedCoeffsBounded_of_radius_le h1 hΛ'1) (weightedCoeffsBounded_of_radius_le h2 hΛ'2)
    (fun i => weightedCoeffsBounded_of_radius_le (hM i) hΛ'ρ) (weightedCoeffsBounded_of_radius_le h3 hΛ'3) hR01 hδ1 (le_refl ε) hL
  refine ⟨Λ', hΛ', max R0 δ, fun n => ?_⟩
  by_cases hn : N < n.degree
  · exact le_max_of_le_right (key n hn)
  · have := weightedCoeffsBounded_of_radius_le h3 hΛ'3 n
    rw [hxdef, coeff_truncate, if_pos (by omega)] at this
    exact le_max_of_le_left this

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
