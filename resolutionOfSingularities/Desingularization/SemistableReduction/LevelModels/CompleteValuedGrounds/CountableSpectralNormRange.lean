import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.CompleteValuedFieldWithParameter
noncomputable section
open Polynomial
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
universe u

theorem one_le_eval₂ {kk L : Type*} [Field kk] [IsAlgClosed kk] [Field L] (N : L → ℝ) (hmul : ∀ a b, N (a * b) = N a * N b)
    (φ : kk →+* L) (h1 : ∀ c, c ≠ 0 → N (φ c) = 1) (x : L) (hx : ∀ γ : kk, 1 ≤ N (x - φ γ)) :
    ∀ (n : ℕ) (Q : kk[X]), Q.natDegree = n → Q ≠ 0 → 1 ≤ N (eval₂ φ x Q) := by
  intro n
  induction n with
  | zero =>
    intro Q hn hQ
    have hc : Q.coeff 0 ≠ 0 := by
      intro h0
      apply hQ
      rw [eq_C_of_natDegree_eq_zero hn, h0, C_0]
    rw [eq_C_of_natDegree_eq_zero hn, eval₂_C, h1 _ hc]
  | succ n ih =>
    intro Q hn hQ
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root Q (by
      rw [degree_eq_natDegree hQ, hn]
      exact_mod_cast (Nat.succ_ne_zero n))
    obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 hγ
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hd : Q'.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero γ) hQ', natDegree_X_sub_C] at hn
      omega
    rw [eval₂_mul, hmul, eval₂_sub, eval₂_X, eval₂_C]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (hx γ) (ih Q' hd hQ') zero_le_one (le_trans zero_le_one (hx γ))

variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem range_spectralNorm_algebraicClosure_countable (B : CompleteValuedFieldWithParameter kk F) : (Set.range (spectralNorm B.K (AlgebraicClosure B.K))).Countable := by
  refine Set.Countable.mono ?_ ((Set.countable_range (fun p : ℤ × ℕ => (Real.exp p.1) ^ (1 / (p.2 : ℝ)))).union
    (Set.countable_range (fun m : ℕ => (0 : ℝ) ^ (1 / (m : ℝ)))))
  rintro _ ⟨x, rfl⟩
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  by_cases h : (minpoly B.K x).coeff 0 = 0
  · right
    exact ⟨(minpoly B.K x).natDegree, by rw [h, norm_zero]⟩
  · left
    obtain ⟨n, hn⟩ := B.h5 _ h
    exact ⟨(n, (minpoly B.K x).natDegree), by rw [hn]⟩

theorem exists_spectralNorm_sub_algebraMap_lt_one [IsAlgClosed kk] (B : CompleteValuedFieldWithParameter kk F) (x : AlgebraicClosure B.K) (hx : spectralNorm B.K (AlgebraicClosure B.K) x ≤ 1) :
    ∃ c : kk, spectralNorm B.K (AlgebraicClosure B.K) (x - algebraMap B.K (AlgebraicClosure B.K) (algebraMap kk B.K c)) < 1 := by
  have hmul : ∀ a b : AlgebraicClosure B.K, spectralNorm B.K (AlgebraicClosure B.K) (a * b) =
      spectralNorm B.K (AlgebraicClosure B.K) a * spectralNorm B.K (AlgebraicClosure B.K) b := fun a b =>
    map_mul (spectralMulAlgNorm B.K (AlgebraicClosure B.K)) a b
  have hna : IsNonarchimedean (spectralNorm B.K (AlgebraicClosure B.K)) := isNonarchimedean_spectralNorm
  have hext : ∀ f : B.K, spectralNorm B.K (AlgebraicClosure B.K) (algebraMap B.K (AlgebraicClosure B.K) f) = ‖f‖ :=
    fun f => spectralNorm_extends f
  have hneg : ∀ a : AlgebraicClosure B.K, spectralNorm B.K (AlgebraicClosure B.K) (-a) = spectralNorm B.K (AlgebraicClosure B.K) a := by
    intro a
    have e : -a = algebraMap B.K (AlgebraicClosure B.K) (-1) * a := by simp
    rw [e, hmul, hext, norm_neg, norm_one, one_mul]
  have hpow : ∀ i : ℕ, spectralNorm B.K (AlgebraicClosure B.K) (x ^ i) ≤ 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero, spectralNorm_one]
    | succ i ih =>
      rw [pow_succ, hmul]
      exact mul_le_one₀ ih (spectralNorm_nonneg _) hx
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → AlgebraicClosure B.K), (∀ i ∈ s, spectralNorm B.K (AlgebraicClosure B.K) (f i) < 1) →
      spectralNorm B.K (AlgebraicClosure B.K) (∑ i ∈ s, f i) < 1 := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, spectralNorm_zero]
      exact one_pos
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (hna _ _) (max_lt (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
  by_contra hcon
  push Not at hcon
  have hPm : (minpoly B.K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hco : ∀ n, ‖(minpoly B.K x).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hPm).1 hx
  choose c hc using fun n => B.h2 ((minpoly B.K x).coeff n) (hco n)
  have hcd : c (minpoly B.K x).natDegree ≠ 0 := by
    intro h0
    have := hc (minpoly B.K x).natDegree
    rw [h0, map_zero, sub_zero, hPm.coeff_natDegree, norm_one] at this
    exact lt_irrefl _ this
  have hQ : (∑ i ∈ Finset.range ((minpoly B.K x).natDegree + 1), monomial i (c i) : kk[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun q : kk[X] => q.coeff (minpoly B.K x).natDegree) h0
    simp only [finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_self, if_pos, Polynomial.coeff_zero] at this
    exact hcd this
  have h0 : ∑ i ∈ Finset.range ((minpoly B.K x).natDegree + 1),
      algebraMap B.K (AlgebraicClosure B.K) ((minpoly B.K x).coeff i) * x ^ i = 0 := by
    have := minpoly.aeval B.K x
    rw [aeval_eq_sum_range] at this
    simpa [Algebra.smul_def] using this
  have hev : eval₂ ((algebraMap B.K (AlgebraicClosure B.K)).comp (algebraMap kk B.K)) x
      (∑ i ∈ Finset.range ((minpoly B.K x).natDegree + 1), monomial i (c i) : kk[X]) =
      - ∑ i ∈ Finset.range ((minpoly B.K x).natDegree + 1),
        algebraMap B.K (AlgebraicClosure B.K) ((minpoly B.K x).coeff i - algebraMap kk B.K (c i)) * x ^ i := by
    rw [eval₂_finsetSum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_monomial, RingHom.comp_apply, map_sub]
    ring
  have hlt : spectralNorm B.K (AlgebraicClosure B.K) (eval₂ ((algebraMap B.K (AlgebraicClosure B.K)).comp (algebraMap kk B.K)) x
      (∑ i ∈ Finset.range ((minpoly B.K x).natDegree + 1), monomial i (c i) : kk[X])) < 1 := by
    rw [hev, hneg]
    refine hsum _ _ fun i _ => ?_
    rw [hmul, hext]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hc i) (hpow i)
  exact absurd (one_le_eval₂ _ hmul ((algebraMap B.K (AlgebraicClosure B.K)).comp (algebraMap kk B.K))
    (fun c hc0 => by rw [RingHom.comp_apply, hext, B.h1 c hc0]) x hcon _ _ rfl hQ) (not_le.2 hlt)

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
