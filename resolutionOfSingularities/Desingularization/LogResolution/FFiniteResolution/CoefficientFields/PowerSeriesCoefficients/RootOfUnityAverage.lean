import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientBoundedSeries
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def rootOfUnityAverage (N k : ℕ) (ζ : Ω) (f : Ω → Ω) : Ω := (N : Ω)⁻¹ * ∑ t ∈ Finset.range N, (ζ ^ t) ^ k * f (ζ ^ t)

theorem sum_range_pow_pow_eq_ite {N : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ t ∈ Finset.range N, (ζ ^ t) ^ m = if N ∣ m then (N : Ω) else 0 := by
  have e : ∀ t, (ζ ^ t) ^ m = (ζ ^ m) ^ t := fun t => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]; simp
  · have h1 : ζ ^ m - 1 ≠ 0 := sub_ne_zero.2 fun h' => h ((hζ.pow_eq_one_iff_dvd m).1 h')
    have h2 := geom_sum_mul (ζ ^ m) N
    rw [← pow_mul, mul_comm m N, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1

theorem rootOfUnityAverage_eval_eq_sum_coeff {N k : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) (hN : (N : Ω) ≠ 0) (P : Polynomial Ω) :
    rootOfUnityAverage N k ζ (fun z => P.eval z) = ∑ m ∈ Finset.range (P.natDegree + 1), if N ∣ k + m then P.coeff m else 0 := by
  unfold rootOfUnityAverage
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : ∀ t, (N : Ω)⁻¹ * ((ζ ^ t) ^ k * (P.coeff m * (ζ ^ t) ^ m)) = (N : Ω)⁻¹ * P.coeff m * (ζ ^ t) ^ (k + m) :=
    fun t => by rw [pow_add]; ring
  simp only [this]
  rw [← Finset.mul_sum, sum_range_pow_pow_eq_ite hζ]
  split_ifs
  · field_simp
  · simp

theorem rootOfUnityAverage_sub (N k : ℕ) (ζ : Ω) (f g : Ω → Ω) : rootOfUnityAverage N k ζ f - rootOfUnityAverage N k ζ g = rootOfUnityAverage N k ζ (fun z => f z - g z) := by
  unfold rootOfUnityAverage; rw [← mul_sub, ← Finset.sum_sub_distrib]; simp only [mul_sub]

theorem rootOfUnityAverage_const_mul (N k : ℕ) (ζ c : Ω) (f : Ω → Ω) : rootOfUnityAverage N k ζ (fun z => c * f z) = c * rootOfUnityAverage N k ζ f := by
  unfold rootOfUnityAverage; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

theorem valuation_rootOfUnityAverage_lt {N k : ℕ} {ζ : Ω} (hN : w (N : Ω) = 1) (hζ : w ζ = 1) {f : Ω → Ω} {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ t < N, w (f (ζ ^ t)) < ε) : w (rootOfUnityAverage N k ζ f) < ε := by
  unfold rootOfUnityAverage
  rw [map_mul, map_inv₀, hN, inv_one, one_mul]
  refine w.map_sum_lt hε.ne' fun t ht => ?_
  rw [map_mul, map_pow, map_pow, hζ, one_pow, one_pow, one_mul]
  exact h t (Finset.mem_range.1 ht)

theorem rootOfUnityAverage_eval_mem {N k : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) (hN : (N : Ω) ≠ 0) (H : Subring Ω) {P : Polynomial Ω}
    (hP : P ∈ Polynomial.lifts H.subtype) : rootOfUnityAverage N k ζ (fun z => P.eval z) ∈ H := by
  rw [rootOfUnityAverage_eval_eq_sum_coeff hζ hN]
  refine H.sum_mem fun m _ => ?_
  split_ifs
  · obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts P).1 hP m
    rw [← hx]; exact x.2
  · exact H.zero_mem

theorem exists_rootOfUnityAverage_sub_partialSum_lt {N k : ℕ} {ζ : Ω} (hN : w (N : Ω) = 1) (hζ : w ζ = 1) (T : ℕ → Polynomial Ω) (f : Ω → Ω)
    (h : ∀ t, ValuationHasSum w (fun j => (T j).eval (ζ ^ t)) (f (ζ ^ t))) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ M₀, ∀ M, M₀ ≤ M → w (rootOfUnityAverage N k ζ f - rootOfUnityAverage N k ζ (fun z => (∑ j ∈ Finset.range M, T j).eval z)) < ε := by
  choose n hn using fun t => h t ε hε
  refine ⟨(Finset.range N).sup n, fun M hM => ?_⟩
  rw [rootOfUnityAverage_sub]
  refine valuation_rootOfUnityAverage_lt w hN hζ hε fun t ht => ?_
  rw [eval_finsetSum]
  exact hn t M ((Finset.le_sup (f := n) (Finset.mem_range.2 ht)).trans hM)

theorem valuation_eval_le_one (H : Subring Ω) (hH : ∀ x ∈ H, w x ≤ 1) {P : Polynomial Ω} (hP : P ∈ Polynomial.lifts H.subtype)
    {z : Ω} (hz : w z ≤ 1) : w (P.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun m _ => ?_
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts P).1 hP m
  rw [map_mul, map_pow, ← hx]
  exact mul_le_one' (hH _ x.2) (pow_le_one' hz m)

theorem mem_of_valuationHasSum_eq_mul_eval_monic (p : ℕ) [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (H : Subring Ω) (hH : ∀ x ∈ H, w x ≤ 1)
    (hcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ H) → (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ H)
    (hinv : ∀ x ∈ H, w x = 1 → x⁻¹ ∈ H) (T : ℕ → Polynomial Ω) (hT : ∀ j, T j ∈ Polynomial.lifts H.subtype)
    (uu : ℕ → Ω) (hu : ∀ i, uu i ∈ H) (hu0 : w (uu 0) = 1) (hu1 : ∀ i, 1 ≤ i → w (uu i) < 1)
    (P : Polynomial Ω) (hP : P ∈ Polynomial.lifts H.subtype) (hPm : P.Monic) (ψ0 : Ω)
    (h : ∀ z : Ω, w z ≤ 1 → ∃ s : Ω, ValuationHasSum w (fun i => uu i * z ^ i) s ∧
      ValuationHasSum w (fun j => (T j).eval z) (ψ0 * s * P.eval z)) : ψ0 ∈ H := by
  classical
  set d := P.natDegree with hd
  set N := p * (d + 1) + 1 with hNdef
  have hp : p.Prime := Fact.out
  have hN1 : (N : Ω) = 1 := by rw [hNdef]; push_cast; rw [CharP.cast_eq_zero Ω p]; ring
  have hN0 : (N : Ω) ≠ 0 := by rw [hN1]; exact one_ne_zero
  have hwN : w (N : Ω) = 1 := by rw [hN1, map_one]
  haveI : NeZero (N : Ω) := ⟨hN0⟩
  have hdN : d < N := by have := hp.one_lt; nlinarith
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic N Ω) (degree_cyclotomic_pos N Ω (by omega)).ne'
  have hζ : IsPrimitiveRoot ζ N := isRoot_cyclotomic_iff.1 hζr
  have hwζ : w ζ = 1 := by
    have := congrArg w hζ.pow_eq_one
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 this
  have hz : ∀ t : ℕ, w (ζ ^ t) ≤ 1 := fun t => by rw [map_pow, hwζ, one_pow]
  let s : Ω → Ω := fun z => if hz : w z ≤ 1 then (h z hz).choose else 0
  have hs : ∀ z (hz : w z ≤ 1), ValuationHasSum w (fun i => uu i * z ^ i) (s z) ∧
      ValuationHasSum w (fun j => (T j).eval z) (ψ0 * s z * P.eval z) := fun z hz => by
    simp only [s, dif_pos hz]; exact (h z hz).choose_spec
  set lam := rootOfUnityAverage N (N - d) ζ (fun z => s z * P.eval z) with hlam
  have hC : ∀ x ∈ H, C x ∈ Polynomial.lifts H.subtype := fun x hx => C_mem_lifts H.subtype ⟨x, hx⟩
  have h1 : ψ0 * lam ∈ H := by
    refine hcl (fun M => rootOfUnityAverage N (N - d) ζ (fun z => (∑ j ∈ Finset.range M, T j).eval z)) _
      (fun M => rootOfUnityAverage_eval_mem hζ hN0 H (Subsemiring.sum_mem _ fun j _ => hT j)) fun ε hε => ?_
    rw [hlam, ← rootOfUnityAverage_const_mul]
    exact exists_rootOfUnityAverage_sub_partialSum_lt w hwN hwζ T _ (fun t => by simpa only [mul_assoc] using (hs _ (hz t)).2) ε hε
  have h2 : lam ∈ H := by
    refine hcl (fun M => rootOfUnityAverage N (N - d) ζ (fun z => (∑ j ∈ Finset.range M, C (uu j) * X ^ j * P).eval z)) _
      (fun M => rootOfUnityAverage_eval_mem hζ hN0 H (Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _
        (Subsemiring.mul_mem _ (hC _ (hu j)) (X_pow_mem_lifts _ j)) hP)) fun ε hε => ?_
    refine exists_rootOfUnityAverage_sub_partialSum_lt w hwN hwζ _ _ (fun t ε hε => ?_) ε hε
    obtain ⟨M, hM⟩ := (hs _ (hz t)).1 ε hε
    refine ⟨M, fun M' hM' => ?_⟩
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← Finset.sum_mul, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le (valuation_eval_le_one w H hH hP (hz t))).trans_lt (hM M' hM')
  have hone : rootOfUnityAverage N (N - d) ζ (fun z => P.eval z) = 1 := by
    rw [rootOfUnityAverage_eval_eq_sum_coeff hζ hN0, Finset.sum_eq_single d]
    · rw [if_pos (by rw [Nat.sub_add_cancel hdN.le])]; exact hPm.coeff_natDegree
    · intro m hm hne
      have := Finset.mem_range.1 hm
      rw [if_neg fun hdv => by have := Nat.le_of_dvd (by omega) hdv; omega]
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn
  have h3 : w (lam - uu 0) < 1 := by
    have e : lam - uu 0 = rootOfUnityAverage N (N - d) ζ (fun z => s z * P.eval z - uu 0 * P.eval z) := by
      rw [← rootOfUnityAverage_sub, rootOfUnityAverage_const_mul, hone, mul_one]
    rw [e]
    refine valuation_rootOfUnityAverage_lt w hwN hwζ one_pos fun t _ => ?_
    rw [← sub_mul, map_mul]
    refine (mul_le_of_le_one_right zero_le (valuation_eval_le_one w H hH hP (hz t))).trans_lt ?_
    obtain ⟨M, hM⟩ := (hs _ (hz t)).1 1 one_pos
    have hM' := hM (M + 1) (Nat.le_succ M)
    rw [Finset.sum_range_succ'] at hM'
    have e2 : s (ζ ^ t) - uu 0 = (s (ζ ^ t) - (∑ i ∈ Finset.range M, uu (i + 1) * (ζ ^ t) ^ (i + 1) + uu 0 * (ζ ^ t) ^ 0)) +
        ∑ i ∈ Finset.range M, uu (i + 1) * (ζ ^ t) ^ (i + 1) := by ring
    rw [e2]
    refine w.map_add_lt hM' (w.map_sum_lt one_ne_zero fun i _ => ?_)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one' (hz t) _)).trans_lt (hu1 _ (by omega))
  have h4 : w lam = 1 := by
    have e : lam = uu 0 + (lam - uu 0) := by ring
    rw [e, w.map_add_eq_of_lt_left (by rw [hu0]; exact h3), hu0]
  have h0 : lam ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have := H.mul_mem h1 (hinv _ h2 h4)
  rwa [mul_inv_cancel_right₀ h0] at this

theorem monic_sum_mul_X_pow_sub_C_pow (q K : ℕ) (Pk : ℕ → Polynomial Ω) (a : Ω) (hq : 0 < q) (hd : ∀ k, (Pk k).natDegree < q)
    (hm : (Pk K).Monic) : (∑ k ∈ Finset.range (K + 1), Pk k * (X ^ q - C a) ^ k).Monic := by
  have hG : (X ^ q - C a : Polynomial Ω).Monic := monic_X_pow_sub_C a hq.ne'
  have hGd : (X ^ q - C a : Polynomial Ω).natDegree = q := natDegree_X_pow_sub_C _
  rw [Finset.sum_range_succ]
  refine (hm.mul (hG.pow K)).add_of_right ?_
  rw [degree_eq_natDegree (hm.mul (hG.pow K)).ne_zero, hm.natDegree_mul (hG.pow K), hG.natDegree_pow, hGd]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k hk => ?_)
  refine degree_le_natDegree.trans_lt ?_
  have h1 : (Pk k * (X ^ q - C a) ^ k).natDegree ≤ (Pk k).natDegree + k * q := by
    refine natDegree_mul_le.trans ?_
    rw [hG.natDegree_pow, hGd]
  have h2 := Finset.mem_range.1 hk
  have h3 := hd k
  have : (Pk k * (X ^ q - C a) ^ k).natDegree < (Pk K).natDegree + K * q := by nlinarith
  exact_mod_cast this

end

variable {p : ℕ} [Fact p.Prime]

theorem monomialFactorMemCompletion : CoeffBoundedSeries.MonomialFactorMemCompletion.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL
  classical
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  obtain ⟨hc, hb, -⟩ := hH.2.2.1.2
  have hRw : ∀ x : rc.Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring rc.Sp x.2
  obtain ⟨hloc, hnoe, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ σ.κ σ.l σ.ffin σ.vff σ.thick rc.Sp
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff rc.Sp)
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : rc.Sp.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : rc.Sp.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj0 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop x).2.1 hx)
  have hle : σ.ch.ambientSubring ≤ rc.Sp.ambientSubring := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 (show x ∈ σ.ch.S.map σ.l.val from hx)
    exact Subalgebra.mem_map.2 ⟨y, hC.2.2.2.1.1.1 hy, rfl⟩
  have ha' : (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j ∈ rc.Sp.ambientSubring := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hL'⟩ := hC
    exact hL'.1
  let H := AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring hRw
  have hm : ∀ x ∈ rc.Sp.ambientSubring, x ∈ H := fun x hx => AdicCompletionMembership.mem_adicCompletion_of_mem w rc.Sp.ambientSubring hx
  have hCm : ∀ x ∈ H, C x ∈ Polynomial.lifts H.subtype := fun x hx => C_mem_lifts H.subtype ⟨x, hx⟩
  obtain ⟨-, hu, hu0, hu1, -, hPk, hdeg, -, hmon, hsum, -⟩ := hL
  have hneg : C (-((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) ∈ Polynomial.lifts H.subtype :=
    hCm _ (H.neg_mem (hm _ ha'))
  refine mem_of_valuationHasSum_eq_mul_eval_monic w p H (fun x hx => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w rc.Sp.ambientSubring hRw hx)
    (fun f x hf hx => AdicExpansion.mem_adicCompletion_of_tendsto w rc.Sp.ambientSubring hinj hf hx)
    (fun x hx h1 => ClosedBallIdeal.inv_mem_adicCompletion w (fun y hy => ExchangeNextChart.inv_mem_ambientSubring rc.Sp y.2 hy) hx h1)
    (fun i => C (σ.Ψ i) * (C rc.c + C rc.b * X) ^ i) (fun i => ?_) uu hu hu0 hu1
    (∑ k ∈ Finset.range (K + 1), Pk k * (X ^ p ^ rc.j - C ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) ^ k) ?_
    (monic_sum_mul_X_pow_sub_C_pow _ K Pk _ (pow_pos (Fact.out : p.Prime).pos _) hdeg hmon) ψ0 fun z hz => ?_
  · exact Subsemiring.mul_mem _ (hCm _ (ClosedBallIdeal.adicCompletion_mono w hle (σ.hΨ i))) (Subsemiring.pow_mem _
      (Subsemiring.add_mem _ (hCm _ (hm _ hc)) (Subsemiring.mul_mem _ (hCm _ (hm _ hb)) (X_mem_lifts _))) i)
  · refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hPk k i⟩, rfl⟩) (Subsemiring.pow_mem _ ?_ k)
    rw [sub_eq_add_neg, ← C_neg]
    exact Subsemiring.add_mem _ (X_pow_mem_lifts _ _) hneg
  · obtain ⟨s, h1, h2⟩ := hsum z hz
    refine ⟨s, h1, ?_⟩
    simpa only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_finsetSum, eval_sub] using h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage
