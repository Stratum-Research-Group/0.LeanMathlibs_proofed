import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OverconvergentField
open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

noncomputable def toMvPowerSeriesUnit (θ : K →ₐ[k] PowerSeries K) : K →+* MvPowerSeries Unit K := θ.toRingHom

lemma coeff_toMvPowerSeriesUnit (θ : K →ₐ[k] PowerSeries K) (g : K) (n : Unit →₀ ℕ) :
    MvPowerSeries.coeff n (toMvPowerSeriesUnit θ g) = familyCoeff θ (n ()) g := by
  unfold familyCoeff toMvPowerSeriesUnit
  rw [PowerSeries.coeff_def rfl]; rfl

lemma degree_eq_apply_unit (n : Unit →₀ ℕ) : n.degree = n () := by
  rw [Finsupp.degree_eq_sum]; simp

lemma apply_unit_pos_of_ne_zero {n : Unit →₀ ℕ} (hn : n ≠ 0) : 0 < n () := by
  rw [Nat.pos_iff_ne_zero]
  intro h; apply hn; ext; simpa using h

lemma isConvergentTaylorMap_toMvPowerSeriesUnit (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamilyWithRadius v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (familyCoeff θ m g) * Λ ^ m) Filter.atTop (nhds 0)) :
    IsConvergentTaylorMap (k := k) v (toMvPowerSeriesUnit θ) Λ where
  pos := hF.pos
  const g := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toMvPowerSeriesUnit]; exact hF.const g
  coeff_mul_pow_degree_lt g hg n hn := by
    rw [coeff_toMvPowerSeriesUnit, degree_eq_apply_unit]; exact hF.coeff_mul_pow_degree_lt g hg _ (apply_unit_pos_of_ne_zero hn)
  tail g ε hε := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hconv g).eventually (ge_mem_nhds hε))
    exact ⟨N, fun n hn => by rw [coeff_toMvPowerSeriesUnit, degree_eq_apply_unit]; rw [degree_eq_apply_unit] at hn; exact hN _ hn.le⟩
  alg c n hn := by
    unfold toMvPowerSeriesUnit
    show MvPowerSeries.coeff n (θ (algebraMap k K c)) = 0
    rw [θ.commutes]
    show MvPowerSeries.coeff n (algebraMap k (MvPowerSeries Unit K) c) = 0
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, if_neg hn]

lemma isOverconvergent_of_coeff_eq_zero_of_lt (ψ : K →+* MvPowerSeries Unit K) (Λ : ℝ≥0) (g : K) (N : ℕ)
    (h : ∀ n : Unit →₀ ℕ, N < n () → MvPowerSeries.coeff n (ψ g) = 0) : IsOverconvergent v ψ Λ g := by
  classical
  refine ⟨Λ + 1, by simp, (Finset.range (N + 1)).sup fun m =>
    v (MvPowerSeries.coeff (Finsupp.single () m) (ψ g)) * (Λ + 1) ^ m, fun n => ?_⟩
  rw [degree_eq_apply_unit]
  by_cases hn : N < n ()
  · rw [h n hn]; simp
  · have e : n = Finsupp.single () (n ()) := by ext; simp
    have := Finset.le_sup (f := fun m => v (MvPowerSeries.coeff (Finsupp.single () m) (ψ g)) * (Λ + 1) ^ m)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hn)))
    rw [← e] at this; exact this

theorem isOverconvergent_toMvPowerSeriesUnit (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamilyWithRadius v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (familyCoeff θ m g) * Λ ^ m) Filter.atTop (nhds 0))
    {n : ℕ} (τ : Fin n → K) (hsep : IsSeparatingTranscendenceBasis k τ) (hpol : ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0)
    (g : K) : IsOverconvergent v (toMvPowerSeriesUnit θ) Λ g := by
  refine isOverconvergent_of_separatingTranscendenceBasis (toMvPowerSeriesUnit θ) (isConvergentTaylorMap_toMvPowerSeriesUnit θ hF hconv) τ hsep (fun i => ?_) g
  obtain ⟨N, hN⟩ := hpol i
  exact isOverconvergent_of_coeff_eq_zero_of_lt _ Λ _ N fun n hn => by rw [coeff_toMvPowerSeriesUnit]; exact hN _ hn

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
