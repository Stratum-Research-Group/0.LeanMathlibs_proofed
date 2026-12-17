import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparatingBasisExtension
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

noncomputable def linearTerm (θ : K →ₐ[k] PowerSeries K) : K →+* MvPowerSeries Unit K := θ.toRingHom

lemma coeff_psi (θ : K →ₐ[k] PowerSeries K) (g : K) (n : Unit →₀ ℕ) :
    MvPowerSeries.coeff n (linearTerm θ g) = coeffMap θ (n ()) g := by
  unfold coeffMap linearTerm
  rw [PowerSeries.coeff_def rfl]
  rfl

lemma degree_of_isUnit (n : Unit →₀ ℕ) : n.degree = n () := by
  rw [Finsupp.degree_eq_sum]
  simp

lemma ne_zero_of_isUnit {n : Unit →₀ ℕ} (hn : n ≠ 0) : 0 < n () := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  apply hn
  ext
  simpa using h

lemma psi_satisfies (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamily v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (coeffMap θ m g) * Λ ^ m) Filter.atTop (nhds 0)) :
    AdmissibleData (k := k) v (linearTerm θ) Λ where
  pos := hF.pos
  const g := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psi]
    exact hF.const g
  coeff_mul_pow_degree_lt g hg n hn := by
    rw [coeff_psi, degree_of_isUnit]
    exact hF.coeff_mul_pow_degree_lt g hg _ (ne_zero_of_isUnit hn)
  tail g ε hε := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hconv g).eventually (ge_mem_nhds hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [coeff_psi, degree_of_isUnit]
    rw [degree_of_isUnit] at hn
    exact hN _ hn.le
  alg c n hn := by
    unfold linearTerm
    show MvPowerSeries.coeff n (θ (algebraMap k K c)) = 0
    rw [θ.commutes]
    show MvPowerSeries.coeff n (algebraMap k (MvPowerSeries Unit K) c) = 0
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, if_neg hn]

lemma extension_of_coeff_eq_zero (ψ : K →+* MvPowerSeries Unit K) (Λ : ℝ≥0) (g : K) (N : ℕ)
    (h : ∀ n : Unit →₀ ℕ, N < n () → MvPowerSeries.coeff n (ψ g) = 0) : Extension v ψ Λ g := by
  classical
  refine ⟨Λ + 1, by simp, (Finset.range (N + 1)).sup fun m =>
    v (MvPowerSeries.coeff (Finsupp.single () m) (ψ g)) * (Λ + 1) ^ m, fun n => ?_⟩
  rw [degree_of_isUnit]
  by_cases hn : N < n ()
  · rw [h n hn]
    simp
  · have e : n = Finsupp.single () (n ()) := by
      ext
      simp
    have key := Finset.le_sup
      (f := fun m => v (MvPowerSeries.coeff (Finsupp.single () m) (ψ g)) * (Λ + 1) ^ m)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hn)))
    rw [← e] at key
    exact key

theorem extension_linearTerm (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamily v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (coeffMap θ m g) * Λ ^ m) Filter.atTop (nhds 0))
    {n : ℕ} (τ : Fin n → K) (hsep : IsSeparatingBasis k τ) (hpol : ∀ i, ∃ N, ∀ m, N < m → coeffMap θ m (τ i) = 0)
    (g : K) : Extension v (linearTerm θ) Λ g := by
  refine extension_of_isSeparatingBasis (linearTerm θ) (psi_satisfies θ hF hconv) τ hsep (fun i => ?_) g
  obtain ⟨N, hN⟩ := hpol i
  refine extension_of_coeff_eq_zero _ Λ _ N fun m hm => ?_
  rw [coeff_psi]
  exact hN _ hm

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
