import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

namespace SecondPointLinear

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

private theorem secondPointLinear_maximalIdeal_le_span :
    seriesMaximalIdeal σ k ≤ Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  classical
  intro h hh
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | b ≠ 0} → b ≤ c → c ∈ {b : σ →₀ ℕ | b ≠ 0} := by
    intro b c hb hbc hc
    rw [hc] at hbc
    exact hb (nonpos_iff_eq_zero.1 hbc)
  have h1 : h ∈ Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) ''
      {b : σ →₀ ℕ | b ≠ 0}) := by
    refine (centreIdeal_mem_span_monomial_iff hU h).2 fun b hb hb0 => hb ?_
    rw [hb0, coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 hh
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hb
  have ht' : b t ≠ 0 := by simpa using ht
  have e : (monomial b (1 : k) : MvPowerSeries σ k) =
      X t * monomial (b - Finsupp.single t 1) 1 := by
    rw [← pow_one (X t), X_pow_eq, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht'))]
  show (monomial b (1 : k) : MvPowerSeries σ k) ∈ Ideal.span (Set.range X)
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, rfl⟩)

private theorem secondPointLinear_linearPart_eq_zero {G : MvPowerSeries σ k}
    (hG : G ∈ seriesMaximalIdeal σ k ^ 2) : linearPart G = 0 := by
  classical
  funext t
  rw [← le_seriesOrder_iff_mem_pow] at hG
  have hlt : ((Finsupp.single t (1 : ℕ)).degree : ℕ∞) < G.order :=
    lt_of_lt_of_le (by simp) hG
  exact coeff_of_lt_order hlt

private theorem secondPointLinear_linearPart_sum (c : σ → k) (Y : σ → MvPowerSeries σ k) :
    linearPart (∑ i, C (c i) * Y i) = ∑ i, c i • linearPart (Y i) := by
  funext t
  simp only [linearPart, map_sum, coeff_C_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem secondPointLinear_sub_mem_sq {G : MvPowerSeries σ k} (hG : constantCoeff G = 0) :
    G - ∑ i, C (linearPart G i) * X i ∈ seriesMaximalIdeal σ k ^ 2 := by
  classical
  have hLm : (∑ i, C (linearPart G i) * X i : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal i)
  refine FormalInverseFunction.mem_sq_of_linearPart_eq_zero
    (Ideal.sub_mem _ (mem_seriesMaximalIdeal.2 hG) hLm) ?_
  rw [← linearPartMap_apply, map_sub, linearPartMap_apply, linearPartMap_apply,
    secondPointLinear_linearPart_sum]
  simp only [linearPart_X]
  funext t
  simp [Finset.sum_apply, Pi.single_apply]

private theorem secondPointLinear_linearPart_eq_of_sub_mem {F G : MvPowerSeries σ k}
    (h : F - G ∈ seriesMaximalIdeal σ k ^ 2) : linearPart F = linearPart G := by
  have h0 := secondPointLinear_linearPart_eq_zero h
  rw [← sub_eq_zero, ← linearPartMap_apply, ← linearPartMap_apply, ← map_sub,
    linearPartMap_apply, h0]

theorem linearPart_eq_sum_of_straighten (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    {T : σ → MvPowerSeries σ k} (hψ : ∀ l, ψ (T l) = X l) {G : MvPowerSeries σ k}
    (hG : constantCoeff G = 0) :
    linearPart G = ∑ l, linearPart (ψ G) l • linearPart (T l) := by
  have hH : ψ G ∈ seriesMaximalIdeal σ k := by
    have := FormalInverseFunction.algEquiv_mem_pow ψ (n := 1)
      (by rw [pow_one]; exact mem_seriesMaximalIdeal.2 hG)
    rwa [pow_one] at this
  have hsq := FormalInverseFunction.algEquiv_mem_pow ψ.symm
    (secondPointLinear_sub_mem_sq (mem_seriesMaximalIdeal.1 hH))
  have hT : ∀ l, ψ.symm (X l) = T l := fun l => by rw [← hψ l, AlgEquiv.symm_apply_apply]
  rw [map_sub, AlgEquiv.symm_apply_apply, map_sum] at hsq
  have hCs : ∀ c, ψ.symm (C c) = C c := fun c => ψ.symm.commutes c
  simp only [map_mul, hCs, hT] at hsq
  rw [secondPointLinear_linearPart_eq_of_sub_mem hsq]
  exact secondPointLinear_linearPart_sum _ _

theorem linearPart_map_semilinear (τ : MvPowerSeries σ k →+* MvPowerSeries σ k) (κ : k →+* k)
    (D : Matrix σ σ k) (hC : ∀ c, τ (C c) = C (κ c)) (hX : ∀ i, τ (X i) = ∑ m, C (D i m) * X m)
    {G : MvPowerSeries σ k} (hG : constantCoeff G = 0) :
    linearPart (τ G) = fun m => ∑ i, κ (linearPart G i) * D i m := by
  classical
  have hm : Ideal.map τ (seriesMaximalIdeal σ k) ≤ seriesMaximalIdeal σ k := by
    refine le_trans (Ideal.map_mono secondPointLinear_maximalIdeal_le_span) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hX i]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal m)
  have hm2 : Ideal.map τ (seriesMaximalIdeal σ k ^ 2) ≤ seriesMaximalIdeal σ k ^ 2 := by
    rw [Ideal.map_pow, sq, sq]
    exact Ideal.mul_mono hm hm
  have hsq := hm2 (Ideal.mem_map_of_mem τ (secondPointLinear_sub_mem_sq hG))
  rw [map_sub, map_sum] at hsq
  simp only [map_mul, hC, hX] at hsq
  rw [secondPointLinear_linearPart_eq_of_sub_mem hsq]
  funext t
  simp only [linearPart, map_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end SecondPointLinear

end LargeCharacteristic

end
