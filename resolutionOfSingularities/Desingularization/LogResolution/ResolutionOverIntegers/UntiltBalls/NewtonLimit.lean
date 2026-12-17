import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.NewtonImprovement
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_limit_of_untiltNorm_succ_sub_le_pow {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t < 1) (z : ℕ → WittVector p O)
    (hz : ∀ j, untiltNorm V ξ (z (j + 1) - z j) ≤ t ^ j) :
    ∃ Lm : WittVector p O, ∀ j, untiltNorm V ξ (Lm - z j) ≤ t ^ j := by
  classical
  obtain ⟨ϖ, hϖ⟩ := V.exists_val t ht0 ht1.le
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; rw [Valuation.map_zero] at hϖ; exact ht0.ne' hϖ.symm
  have hmem4 := (hN ξ hξ).2.2.2.1
  have hstep : ∀ j, ∃ a b : WittVector p O,
      a * WittVector.teichmuller p (ϖ ^ j) + b * ξ = z (j + 1) - z j := by
    intro j
    exact Ideal.mem_span_pair.1 ((hmem4 _ _).1 (by rw [map_pow, hϖ]; exact hz j))
  choose a b hab using hstep
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ → WittVector p O,
      w = fun j => z 0 + ∑ i ∈ Finset.range j, a i * WittVector.teichmuller p (ϖ ^ i) :=
    ⟨_, rfl⟩
  have hw : ∀ j, z j - w j ∈ Ideal.span {ξ} := by
    intro j
    induction j with
    | zero => simp [hwdef]
    | succ j ih =>
      have e : z (j + 1) - w (j + 1) = (z j - w j) + b j * ξ := by
        have := hab j
        simp only [hwdef, Finset.sum_range_succ]
        linear_combination (-1 : WittVector p O) * this
      rw [e]; exact Ideal.add_mem _ ih (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ξ))
  have hup : ∀ m k, m ≤ k → w k - w m ∈ Ideal.span {WittVector.teichmuller p ϖ} ^ m := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have e : w (k + 1) - w m = (w k - w m) + a k * WittVector.teichmuller p ϖ ^ k := by
        simp only [hwdef, Finset.sum_range_succ, map_pow]; ring
      rw [e]
      refine Ideal.add_mem _ ih (Ideal.mul_mem_left _ _ ?_)
      exact Ideal.pow_le_pow_right hmk (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)
  have hI := (hA ϖ hϖ0 (by rw [hϖ]; exact ht1)).toIsPrecomplete
  obtain ⟨Lm, hLm⟩ := hI.prec (f := w) (fun {m k} hmk => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (hup m k hmk))
  refine ⟨Lm, fun j => ?_⟩
  have h1 : Lm - w j ∈ Ideal.span {WittVector.teichmuller p ϖ} ^ j := by
    have := SModEq.sub_mem.1 (hLm j)
    rw [smul_eq_mul, Ideal.mul_top] at this
    rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 this
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have hN1 : untiltNorm V ξ (Lm - w j) ≤ t ^ j := by
    rw [← hc, untiltNorm_mul hN hξ, untiltNorm_pow hN hξ, untiltNorm_teichmuller hN hξ, hϖ]
    exact mul_le_of_le_one_left zero_le (untiltNorm_le_one hN hξ c)
  rw [untiltNorm_eq_of_sub_mem_span hN hξ (x := Lm - z j) (y := Lm - w j)
    (by have := (Ideal.span {ξ}).neg_mem (hw j); convert this using 1; ring)]
  exact hN1

theorem exists_isOpenUnitBallPoint_sub_mem_span_of_lt_sq {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) {n : ℕ} (hS : SharpSurjective V) (hE : ExistsBallPoint V n)
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    (hE0 : ∀ i, constantCoeff (E i) = 0) {m r : ℝ≥0} (hm : untiltNorm V ξ (jacobianDet E) = m)
    (hm1 : m ≤ 1) (hr : r < m ^ 2) (ε : Fin n → O) (hεr : ∀ i, V.v (ε i) ≤ r) :
    ∃ (ε' : Fin n → O)
      (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε' ψ' ∧ (∀ k, V.v (ε' k) ≤ r / m) ∧
      ∀ i, WittVector.teichmuller p (ε i) - ψ' (E i) ∈ Ideal.span {ξ} := by
  classical
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ m) with h | h
    · rw [← h] at hr; exact absurd hr (by simp)
    · exact h
  have hmm : m ^ 2 ≤ m := by rw [sq]; exact mul_le_of_le_one_left zero_le hm1
  have hrm : r < m := lt_of_lt_of_le hr hmm
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ≥0, S = r / m := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ≥0, t = r / m ^ 2 := ⟨_, rfl⟩
  have hS1 : S < 1 := by rw [hSdef]; exact (div_lt_one hm0).2 hrm
  have ht1 : t < 1 := by rw [htdef]; exact (div_lt_one (pow_pos hm0 2)).2 hr
  have hr1 : r ≤ 1 := (hrm.trans_le hm1).le
  let Inv : ℕ → (Fin n → O) ×
      (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) → Prop :=
    fun j x =>
      IsOpenUnitBallPoint V x.1 x.2 ∧ (∀ k, V.v (x.1 k) ≤ S) ∧
        ∀ i, untiltNorm V ξ (WittVector.teichmuller p (ε i) - x.2 (E i)) ≤ r * t ^ j
  have step : ∀ j x, Inv j x → ∃ y, Inv (j + 1) y ∧
      ∀ k, untiltNorm V ξ (WittVector.teichmuller p (y.1 k) - WittVector.teichmuller p (x.1 k))
        ≤ S * t ^ j := by
    rintro j ⟨ε', ψ'⟩ ⟨h1, h2, h3⟩
    have htj : t ^ j ≤ 1 := pow_le_one₀ zero_le ht1.le
    have hρm : r * t ^ j / m = S * t ^ j := by rw [hSdef, mul_div_right_comm]
    have hSle : S * t ^ j ≤ S := mul_le_of_le_one_right zero_le htj
    have hmax : max S (r * t ^ j / m) = S := by rw [hρm]; exact max_eq_left hSle
    obtain ⟨ε'', ψ'', g1, g2, g3, g4⟩ := exists_newton_improvement hN hξ hS hE E hm hm0
      (ρ := r * t ^ j) (S := S) ((mul_le_of_le_one_right zero_le htj).trans hrm.le)
      (by rw [hmax]; exact hS1) (fun i => WittVector.teichmuller p (ε i)) ε' ψ' h1 h2 h3
    have hfin : S * (S * t ^ j) = r * t ^ (j + 1) := by
      have hmne : m ≠ 0 := hm0.ne'
      rw [pow_succ, htdef, hSdef]; field_simp; try ring
    refine ⟨(ε'', ψ''), ⟨g1, fun k => (g2 k).trans hmax.le, fun i => (g4 i).trans ?_⟩,
      fun k => ?_⟩
    · rw [hmax, hρm, hfin]
    · rw [← hρm]; exact g3 k
  obtain ⟨ψ₀, hψ₀⟩ := hE (fun _ => 0) (fun _ => by rw [Valuation.map_zero]; exact zero_lt_one)
  have h0 : Inv 0 ((fun _ => 0), ψ₀) := by
    refine ⟨hψ₀, fun k => by simp, fun i => ?_⟩
    rw [pow_zero, mul_one]
    refine untiltNorm_sub_le hN hξ (by rw [untiltNorm_teichmuller hN hξ]; exact hεr i) ?_
    have := untiltNorm_le_of_constantCoeff_eq_zero hN hξ ψ₀ (s := 0)
      (fun k => by rw [hψ₀.2 k, untiltNorm_teichmuller hN hξ, Valuation.map_zero]) (E i) (hE0 i)
    exact this.trans zero_le
  have : Nonempty ((Fin n → O) ×
      (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)) :=
    ⟨((fun _ => 0), ψ₀)⟩
  choose! F hF using step
  let seq : ℕ → (Fin n → O) ×
      (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) := fun j =>
    Nat.rec ((fun _ => 0), ψ₀) (fun j x => F j x) j
  have hseq : ∀ j, seq (j + 1) = F j (seq j) := fun j => rfl
  have hinv : ∀ j, Inv j (seq j) := by
    intro j; induction j with
    | zero => exact h0
    | succ j ih => rw [hseq]; exact (hF j _ ih).1
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ≥0, t₁ = max t (1 / 2) := ⟨_, rfl⟩
  have ht₁0 : 0 < t₁ := by rw [ht₁]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have ht₁1 : t₁ < 1 := by rw [ht₁]; exact max_lt ht1 (by norm_num)
  have htt : ∀ j, t ^ j ≤ t₁ ^ j := fun j =>
    pow_le_pow_left₀ zero_le (by rw [ht₁]; exact le_max_left _ _) j
  have hzc : ∀ k j, untiltNorm V ξ (WittVector.teichmuller p ((seq (j + 1)).1 k) -
      WittVector.teichmuller p ((seq j).1 k)) ≤ t₁ ^ j := by
    intro k j
    rw [hseq]
    exact ((hF j _ (hinv j)).2 k).trans ((mul_le_of_le_one_left zero_le hS1.le).trans (htt j))
  choose Lm hLm using fun k => exists_limit_of_untiltNorm_succ_sub_le_pow hN hA hξ ht₁0 ht₁1
    (fun j => WittVector.teichmuller p ((seq j).1 k)) (hzc k)
  choose ε' hε' using fun k => hS ξ hξ (Lm k)
  have hv' : ∀ k, V.v (ε' k) ≤ S := by
    intro k
    rw [← untiltNorm_teichmuller hN hξ, ← untiltNorm_eq_of_sub_mem_span hN hξ (hε' k)]
    refine le_of_forall_le_max_pow ht₁1 fun K => ?_
    have e : Lm k = WittVector.teichmuller p ((seq (K + 1)).1 k) +
        (Lm k - WittVector.teichmuller p ((seq (K + 1)).1 k)) := by ring
    rw [e]
    refine (untiltNorm_add_le_max hN hξ _ _).trans (max_le_max ?_ (hLm k (K + 1)))
    rw [untiltNorm_teichmuller hN hξ]; exact (hinv (K + 1)).2.1 k
  obtain ⟨ψ', hψ'⟩ := hE ε' (fun k => lt_of_le_of_lt (hv' k) hS1)
  refine ⟨ε', ψ', hψ', fun k => hSdef ▸ hv' k, fun i => ?_⟩
  rw [← untiltNorm_eq_zero_iff hN hξ]
  refine le_antisymm (le_of_forall_le_max_pow ht₁1 fun K => ?_) zero_le
  rw [max_eq_right zero_le]
  obtain ⟨hb, hSb, hres⟩ := hinv (K + 1)
  have e : WittVector.teichmuller p (ε i) - ψ' (E i) =
      (WittVector.teichmuller p (ε i) - (seq (K + 1)).2 (E i)) +
      ((seq (K + 1)).2 (E i) - ψ' (E i)) := by ring
  rw [e]
  refine untiltNorm_add_le hN hξ ((hres i).trans ?_) ?_
  · exact (mul_le_of_le_one_left zero_le hr1).trans (htt _)
  · refine untiltNorm_sub_le_of_X_sub_le hN hξ _ _ hS1 (fun k => ?_) (fun k => ?_) (fun k => ?_) (E i)
    · rw [hb.2 k, untiltNorm_teichmuller hN hξ]; exact hSb k
    · rw [hψ'.2 k, untiltNorm_teichmuller hN hξ]; exact hv' k
    · rw [hb.2 k, hψ'.2 k, untiltNorm_eq_of_sub_mem_span hN hξ
        (x := WittVector.teichmuller p ((seq (K + 1)).1 k) - WittVector.teichmuller p (ε' k))
        (y := WittVector.teichmuller p ((seq (K + 1)).1 k) - Lm k)
        (by convert hε' k using 1; ring),
        untiltNorm_sub_comm hN hξ]
      exact hLm k (K + 1)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation
