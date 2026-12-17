import Desingularization.LogResolution.UniformizationStates.TaylorDerivation
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

lemma exponentFinsupp_apply (J : Fin n → ℕ) (i : Fin n) : exponentFinsupp J i = J i := by simp [exponentFinsupp]

lemma eq_of_le_of_degree_le {m f : Fin n →₀ ℕ} (h : m ≤ f) (hd : f.degree ≤ m.degree) : m = f := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ f i := by
    by_contra h'
    push Not at h'
    exact hne (Finsupp.ext h')
  have hlt : m.degree < f.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩
  omega

theorem eq_zero_of_sum_evalMonomial_mul_pow_eq_zero {p : ℕ} [Fact p.Prime] [CharP K p] (τ : Fin n → K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (a : (Fin n → Fin p) → K) (ha : ∑ I, evalMonomial τ I * a I ^ p = 0) : a = 0 := by
  classical
  by_contra hne
  set S := Finset.univ.filter (fun I => a I ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨I, hI⟩ : ∃ I, a I ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact ⟨I, by simp [S, hI]⟩
  obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image S
    (fun I : Fin n → Fin p => (exponentFinsupp (fun i => (I i : ℕ))).degree) hS
  set m := exponentFinsupp (fun i => (I0 i : ℕ))
  have hm : ∀ i, m i < p ^ 1 := fun i => by rw [exponentFinsupp_apply, pow_one]; exact (I0 i).isLt
  have hTm : ∀ I : Fin n → Fin p, T (evalMonomial τ I) =
      ∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ (I i : ℕ) := by
    intro I
    simp [evalMonomial, map_prod, map_pow, hT1]
  have key := congrArg (fun x => MvPowerSeries.coeff m (T x)) ha
  simp only [map_sum, map_zero, map_mul, map_pow] at key
  have hterm : ∀ I : Fin n → Fin p, MvPowerSeries.coeff m (T (evalMonomial τ I) * T (a I) ^ p) =
      MvPowerSeries.coeff m (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ (I i : ℕ)) *
        a I ^ p := by
    intro I
    have := coeff_mul_pow_char_pow (p := p) 1 (T (evalMonomial τ I)) (T (a I)) m hm
    rw [pow_one] at this
    rw [this, hT0, hTm]
  simp only [hterm] at key
  rw [Finset.sum_eq_single I0, (supportLE_prod_and_coeff_exponentFinsupp_eq_one τ (fun i => (I0 i : ℕ))).2, one_mul] at key
  · have : a I0 ≠ 0 := by simpa [S] using hI0
    exact this (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp key)
  · intro I _ hI
    by_cases haI : a I = 0
    · rw [haI, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
    · by_contra h
      have hle := (supportLE_prod_and_coeff_exponentFinsupp_eq_one τ (fun i => (I i : ℕ))).1 m (left_ne_zero_of_mul h)
      have hd := hmax I (by simp [S, haI])
      have := eq_of_le_of_degree_le hle hd
      apply hI
      funext i
      have := congrArg (fun g => g i) this
      simp only [m, exponentFinsupp_apply] at this
      exact Fin.ext this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
