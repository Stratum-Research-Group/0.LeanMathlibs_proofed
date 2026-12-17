import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormMultiplicative
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {ι : Type*} {P : Type u} [NormedField P] [IsUltrametricDist P]

instance (priority := 50) instNonarchimedeanRingOfUltrametric : NonarchimedeanRing P :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

lemma norm_tsum_le_of_le {t : ι → P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖t i‖ ≤ C) :
    ‖∑' i, t i‖ ≤ C := by
  classical
  by_cases hs : Summable t
  · have hcl : IsClosed {x : P | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
    exact hcl.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hC

lemma summable_of_finite_ge [CompleteSpace P] {t : ι → P}
    (h : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖t i‖}.Finite) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  simpa [dist_zero_right, not_lt] using h ε hε

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma finite_ge_of_geometric_bound {t : (σ →₀ ℕ) → P} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ I, ‖t I‖ ≤ C * ρ ^ I.degree) (ε : ℝ) (hε : 0 < ε) : {I | ε ≤ ‖t I‖}.Finite := by
  set C' := max C 0 + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC') hρ
  apply (finite_setOf_degree_le (σ := σ) N).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hlt
  push Not at hlt
  have : ‖t I‖ < ε := by
    calc ‖t I‖ ≤ C * ρ ^ I.degree := h I
      _ ≤ C' * ρ ^ N := by
        apply mul_le_mul (by simp [C']; linarith [le_max_left C 0])
          (pow_le_pow_of_le_one hρ0 hρ.le hlt.le) (pow_nonneg hρ0 _) hC'.le
      _ < ε := by rwa [lt_div_iff₀' hC'] at hN
  exact absurd hI (not_le.2 this)

lemma summable_of_geometric_bound [CompleteSpace P] {t : (σ →₀ ℕ) → P} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ I, ‖t I‖ ≤ C * ρ ^ I.degree) : Summable t :=
  summable_of_finite_ge (finite_ge_of_geometric_bound hρ0 hρ h)

end

section
variable {σ : Type} {P : Type u} [NormedField P]

noncomputable def monomial (a : σ → P) (I : σ →₀ ℕ) : P := I.prod fun m e => a m ^ e

lemma monomial_add (a : σ → P) (I J : σ →₀ ℕ) : monomial a (I + J) = monomial a I * monomial a J := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomial_zero (a : σ → P) : monomial a 0 = 1 := by simp [monomial]

lemma monomial_single (a : σ → P) (m : σ) (n : ℕ) : monomial a (Finsupp.single m n) = a m ^ n := by
  simp [monomial, Finsupp.prod_single_index]

lemma norm_monomial_le {a : σ → P} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ) (I : σ →₀ ℕ) :
    ‖monomial a I‖ ≤ ρ ^ I.degree := by
  classical
  rw [monomial, Finsupp.prod, norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha m) _

lemma exists_radius [Finite σ] {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m, ‖a m‖ ≤ ρ := by
  rcases isEmpty_or_nonempty σ with h | h
  · exact ⟨0, le_rfl, zero_lt_one, fun m => (IsEmpty.false m).elim⟩
  · obtain ⟨m₀, hm₀⟩ := Finite.exists_max fun m => ‖a m‖
    exact ⟨‖a m₀‖, norm_nonneg _, ha m₀, hm₀⟩

lemma eval_eq_tsum (a : σ → P) (f : MvPowerSeries σ P) :
    evalAt a f = ∑' I, coeff I f * monomial a I := rfl

variable [LinearOrder σ] [Finite σ] [IsUltrametricDist P]

lemma norm_term_le {a : σ → P} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ)
    {f : MvPowerSeries σ P} (hf : IsBounded f) (I : σ →₀ ℕ) :
    ‖coeff I f * monomial a I‖ ≤ supNorm f * ρ ^ I.degree := by
  rw [norm_mul]
  exact mul_le_mul (norm_coeff_le_supNorm hf I) (norm_monomial_le hρ ha I) (norm_nonneg _) (supNorm_nonneg _)

variable [CompleteSpace P]

lemma summable_eval {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    Summable fun I => coeff I f * monomial a I := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  exact summable_of_geometric_bound hρ0 hρ1 (norm_term_le hρ0 hρ hf)

lemma norm_eval_le {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (f : MvPowerSeries σ P) (hf : IsBounded f) :
    ‖evalAt a f‖ ≤ supNorm f :=
  norm_tsum_le_of_le (supNorm_nonneg _) fun I => by
    have h := norm_term_le zero_le_one ha hf I
    rw [one_pow, mul_one] at h; exact h

lemma eval_add {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f g : MvPowerSeries σ P} (hf : IsBounded f)
    (hg : IsBounded g) : evalAt a (f + g) = evalAt a f + evalAt a g := by
  simp only [eval_eq_tsum, map_add, add_mul]
  exact (summable_eval ha hf).tsum_add (summable_eval ha hg)

lemma eval_C (a : σ → P) (c : P) : evalAt a (C c) = c := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by simp [coeff_C, hI])]
  simp [monomial_zero]

lemma eval_one (a : σ → P) : evalAt a (1 : MvPowerSeries σ P) = 1 := by
  simpa using eval_C a (1 : P)

lemma eval_zero (a : σ → P) : evalAt a (0 : MvPowerSeries σ P) = 0 := by
  simpa using eval_C a (0 : P)

lemma eval_X (a : σ → P) (m : σ) : evalAt a (X m : MvPowerSeries σ P) = a m := by
  classical
  rw [eval_eq_tsum, tsum_eq_single (Finsupp.single m 1) (fun I hI => by simp [coeff_X, hI])]
  simp [monomial_single]

lemma eval_mul {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f g : MvPowerSeries σ P} (hf : IsBounded f)
    (hg : IsBounded g) : evalAt a (f * g) = evalAt a f * evalAt a g := by
  set F : (σ →₀ ℕ) → P := fun I => coeff I f * monomial a I with hF
  set G : (σ →₀ ℕ) → P := fun I => coeff I g * monomial a I with hG
  have h1 : Summable F := summable_eval ha hf
  have h2 : Summable G := summable_eval ha hg
  have h3 : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => F x.1 * G x.2 := h1.mul_of_nonarchimedean h2
  have e := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := F) (g := G) h1 h2 h3
  have e2 : ∀ K : σ →₀ ℕ, coeff K (f * g) * monomial a K =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 * G x.2 := by
    intro K
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), monomial_add]; simp only [F, G]; ring
  change ∑' K, coeff K (f * g) * monomial a K = (∑' I, F I) * ∑' I, G I
  rw [e]; exact tsum_congr e2

lemma eval_neg {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    evalAt a (-f) = -evalAt a f := by
  have := eval_add ha hf (hasBoundedCoeffs_neg hf)
  rw [add_neg_cancel, eval_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma eval_sub {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f g : MvPowerSeries σ P} (hf : IsBounded f)
    (hg : IsBounded g) : evalAt a (f - g) = evalAt a f - evalAt a g := by
  rw [sub_eq_add_neg, eval_add ha hf (hasBoundedCoeffs_neg hg), eval_neg ha hg, sub_eq_add_neg]

lemma eval_pow {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ P} (hf : IsBounded f) (n : ℕ) :
    evalAt a (f ^ n) = evalAt a f ^ n := by
  induction n with
  | zero => simp [eval_one]
  | succ n ih => rw [pow_succ, eval_mul ha (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
