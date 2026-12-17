import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NullSeriesValue
open Filter Topology Finset
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e : ℕ}
variable {T : Subring Ω} {σ : Fin e → Ω}

theorem tendsto_sum_antidiagonal_mul_cofinite_zero {a b : (Fin e →₀ ℕ) → Ω} (ha : Tendsto a cofinite (𝓝 0)) (hb : Tendsto b cofinite (𝓝 0)) :
    Tendsto (fun n => ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) cofinite (𝓝 0) := by
  have hh := tendsto_mul_cofinite_nhds_zero ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ᶠ x : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) in cofinite, ‖a x.1 * b x.2‖ < ε / 2 := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hh).eventually (gt_mem_nhds (half_pos hε))
    exact this
  have hS := Filter.eventually_cofinite.1 h2
  refine Filter.eventually_cofinite.2 ((hS.image fun x => x.1 + x.2).subset fun n hn => ?_)
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hn
  by_contra hne
  have hall : ∀ kl ∈ antidiagonal n, ‖a kl.1 * b kl.2‖ ≤ ε / 2 := by
    intro kl hkl
    by_contra hbad
    push Not at hbad
    apply hne
    refine ⟨kl, ?_, mem_antidiagonal.1 hkl⟩
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hbad.le
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le hall
  linarith

theorem isNullSeriesValue_mul {y₁ y₂ c₁ c₂ : Ω} (h₁ : IsNullSeriesValue T σ y₁ c₁) (h₂ : IsNullSeriesValue T σ y₂ c₂) :
    IsNullSeriesValue T σ (y₁ * y₂) (c₁ * c₂) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h₁
  obtain ⟨b, hb, hbT, hb0, hbs⟩ := h₂
  refine ⟨fun n => ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2, tendsto_sum_antidiagonal_mul_cofinite_zero ha hb,
    fun n => T.sum_mem fun kl _ => T.mul_mem (haT _) (hbT _), ?_, ?_⟩
  · simp [Finsupp.antidiagonal_zero, ha0, hb0]
  · set f := fun d => a d * monomialValue σ d
    set g := fun d => b d * monomialValue σ d
    have hfg : Summable fun x : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) => f x.1 * g x.2 :=
      has.summable.mul_of_nonarchimedean hbs.summable
    have hs := summable_sum_mul_antidiagonal_of_summable_mul hfg
    have ht := has.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hbs.summable hfg
    rw [has.tsum_eq, hbs.tsum_eq] at ht
    have heq : (fun n => ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) =
        fun n => (∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) * monomialValue σ n := by
      funext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← mem_antidiagonal.1 hkl, monomialValue_add]
      simp only [f, g]; ring
    rw [heq] at hs ht
    rw [ht]
    exact hs.hasSum

theorem isNullSeriesValue_sum {ι : Type*} (s : Finset ι) (y c : ι → Ω) (h : ∀ i ∈ s, IsNullSeriesValue T σ (y i) (c i)) :
    IsNullSeriesValue T σ (∑ i ∈ s, y i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNullSeriesValue_const (σ := σ) T.zero_mem
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact isNullSeriesValue_add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isNullSeriesValue_prod {ι : Type*} (s : Finset ι) (y c : ι → Ω) (h : ∀ i ∈ s, IsNullSeriesValue T σ (y i) (c i)) :
    IsNullSeriesValue T σ (∏ i ∈ s, y i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNullSeriesValue_const (σ := σ) T.one_mem
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact isNullSeriesValue_mul (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isNullSeriesValue_det {n : Type*} [Fintype n] [DecidableEq n] (A C : Matrix n n Ω)
    (h : ∀ i j, IsNullSeriesValue T σ (A i j) (C i j)) : IsNullSeriesValue T σ A.det C.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine isNullSeriesValue_sum _ _ _ fun π _ => ?_
  have hp := isNullSeriesValue_prod (T := T) (σ := σ) Finset.univ (fun i => A (π i) i) (fun i => C (π i) i)
    fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · rw [hs, one_smul, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul]; exact isNullSeriesValue_neg hp

theorem norm_le_of_isNullSeriesValue (hGs : GaussNormOfRestrictedSeries.{u}) [CompleteSpace Ω] (S : Subfield Ω) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hGO : IsGaussOver (S : Set Ω) σ r) (hσ : ∀ i, ‖σ i‖ ≤ r) {y c₀ : Ω}
    (h : IsNullSeriesValue S.topologicalClosure.toSubring σ y c₀) : ‖c₀‖ ≤ ‖y‖ := by
  obtain ⟨c, hc, hcT, hc0, hs⟩ := h
  obtain ⟨d₀, hd₀, hmax⟩ := hGs Ω S e σ r hr0 hr1 hGO hσ c hc (fun d => hcT d)
  have hy : ∑' d, c d * ∏ i, σ i ^ d i = y := hs.tsum_eq
  have := hmax 0
  rw [← hd₀, hy, hc0] at this
  simpa using this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
