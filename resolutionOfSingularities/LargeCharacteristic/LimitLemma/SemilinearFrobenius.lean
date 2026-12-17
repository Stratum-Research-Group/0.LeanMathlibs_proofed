import LargeCharacteristic.LimitLemma.AdicSubstitution
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

section SemilinearFrobenius

variable {σ R : Type*} [Fintype σ] [CommRing R]

theorem semilinearFrobenius_decomp (q M : ℕ) (hM : Fintype.card σ * (q - 1) < M)
    (G : MvPowerSeries σ R) (hG : ∀ e : σ →₀ ℕ, e.degree < M → coeff e G = 0) :
    ∃ g : σ → MvPowerSeries σ R, G = ∑ s, X s ^ q * g s ∧
      ∀ s (c : σ →₀ ℕ), c.degree + q < M → coeff c (g s) = 0 := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · refine ⟨fun _ => 0, ?_, fun s => isEmptyElim s⟩
    ext e
    have he : e = 0 := Subsingleton.elim _ _
    subst he
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    exact hG 0 (by simpa using lt_of_le_of_lt (Nat.zero_le _) hM)
  let ch : (σ →₀ ℕ) → σ := fun e => Classical.epsilon fun i => q ≤ e i
  have hch : ∀ e : σ →₀ ℕ, M ≤ e.degree → q ≤ e (ch e) := by
    intro e he
    obtain ⟨i, hi⟩ : ∃ i, q ≤ e i := by
      by_contra h
      push Not at h
      have hle : e.degree ≤ Fintype.card σ * (q - 1) := by
        rw [Finsupp.degree_eq_sum]
        calc ∑ i, e i ≤ ∑ _i : σ, (q - 1) := Finset.sum_le_sum fun i _ => by
                have := h i
                omega
          _ = Fintype.card σ * (q - 1) := by simp
      omega
    exact Classical.epsilon_spec (p := fun i => q ≤ e i) ⟨i, hi⟩
  let g : σ → MvPowerSeries σ R := fun s c =>
    if ch (c + Finsupp.single s q) = s then coeff (c + Finsupp.single s q) G else 0
  have hg : ∀ s c, coeff c (g s) =
      if ch (c + Finsupp.single s q) = s then coeff (c + Finsupp.single s q) G else 0 :=
    fun _ _ => rfl
  have hterm : ∀ s e, coeff e (X s ^ q * g s) = if ch e = s then coeff e G else 0 := by
    intro s e
    rw [X_pow_eq, coeff_monomial_mul, one_mul]
    split_ifs with h1 h2 h2
    · rw [hg, tsub_add_cancel_of_le h1, if_pos h2]
    · rw [hg, tsub_add_cancel_of_le h1, if_neg h2]
    · by_cases hz : coeff e G = 0
      · exact hz.symm
      · exfalso
        have hd : M ≤ e.degree := by
          by_contra hlt
          exact hz (hG e (by omega))
        have := hch e hd
        rw [h2] at this
        exact h1 (Finsupp.single_le_iff.2 this)
    · rfl
  refine ⟨g, ?_, ?_⟩
  · ext e
    rw [map_sum]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  · intro s c hc
    rw [hg]
    split_ifs
    · apply hG
      rw [map_add, Finsupp.degree_single]
      exact hc
    · rfl

end SemilinearFrobenius

section SemilinearCentre

variable {σ k : Type*} [Fintype σ] [Field k]

theorem semilinearCentre_map_varIdeal_le (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) :
    Ideal.map φ (AdicSubst.varIdeal σ k) ≤ AdicSubst.varIdeal σ k := by
  rw [Ideal.map_le_iff_le_comap, AdicSubst.varIdeal, Ideal.span_le]
  rintro _ ⟨s, rfl⟩
  show φ (X s) ∈ AdicSubst.varIdeal σ k
  apply AdicSubst.mem_varIdeal_of_constantCoeff
  by_contra h
  have hu : IsUnit (φ (X s)) := MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit h)
  have hu' : IsUnit (X s : MvPowerSeries σ k) := (isUnit_map_iff φ _).1 hu
  have := MvPowerSeries.isUnit_iff_constantCoeff.1 hu'
  simp at this

theorem semilinearCentre_varIdeal_pow_le (C : Centre σ k) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ s, μ ≤ C.w s) (N : ℕ) : AdicSubst.varIdeal σ k ^ N ≤ C.ideal (N * μ) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  intro g hg
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hmem : φ g ∈ AdicSubst.varIdeal σ k ^ N := by
    have h1 : φ g ∈ Ideal.map φ (AdicSubst.varIdeal σ k ^ N) := Ideal.mem_map_of_mem _ hg
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono (semilinearCentre_map_varIdeal_le φ) N h1
  have hdeg : N ≤ b.degree := by
    by_contra hlt
    exact hb (AdicSubst.coeff_eq_zero_of_mem_varIdeal_pow hmem (by omega))
  have hsum : (b.degree : ℝ) = ∑ s, (b s : ℝ) := by
    rw [Finsupp.degree_eq_sum]
    push_cast
    rfl
  calc (N : ℝ) * μ ≤ (b.degree : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) hμ0
    _ = ∑ s, (b s : ℝ) * μ := by rw [hsum, Finset.sum_mul]
    _ ≤ exponentWeight C.w b :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hμ s) (Nat.cast_nonneg _)

theorem semilinearCentre_pow_mem (C : Centre σ k) {c : ℝ} {Z : MvPowerSeries σ k}
    (hZ : Z ∈ C.ideal c) (m : ℕ) : Z ^ m ∈ C.ideal (m * c) := by
  induction m with
  | zero =>
    rw [pow_zero, C.ideal_of_nonpos (by simp)]
    exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ]
    have := C.ideal_mul_le (m * c) c (Ideal.mul_mem_mul ih hZ)
    convert this using 2
    push_cast
    ring

theorem semilinearCentre_prod_pow_mem (C : Centre σ k) {Z : σ → MvPowerSeries σ k}
    (hZ : ∀ s, Z s ∈ C.ideal (C.w s)) (γ : σ → ℕ) :
    ∏ s, Z s ^ γ s ∈ C.ideal (∑ s, (γ s : ℝ) * C.w s) := by
  classical
  suffices h : ∀ t : Finset σ, ∏ s ∈ t, Z s ^ γ s ∈ C.ideal (∑ s ∈ t, (γ s : ℝ) * C.w s) from
    h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
    exact Submodule.mem_top
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (semilinearCentre_pow_mem C (hZ s) _) ih)

end SemilinearCentre

end LimitLemma

end LargeCharacteristic

end
