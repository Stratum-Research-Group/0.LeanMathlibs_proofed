import Desingularization.SemistableReduction.PolydiscInvariance.BoundaryPermutation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ne_zero_of_isUnitIn_div {R : Subalgebra k K} {a b : K} (h : Desingularization.LogRegularModels.IsUnitIn R (a / b)) : b ≠ 0 := by
  rintro rfl
  exact h.2.1 (div_zero a)

theorem prod_pow_ite_eq {n : ℕ} (x : Fin n → K) (i : Fin n) :
    ∏ j, x j ^ (if i = j then 1 else 0 : ℕ) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), pow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem exists_perm_isUnitIn_div_of_monomials {ξ z : Subalgebra k K} (hzξ : z ≤ ξ) {n m : ℕ} (x : Fin n → K) (x'' : Fin m → K)
    (hnm : m = n) (hxne : ∀ i, x i ≠ 0)
    (hexp : ∀ a : Fin n → ℤ, Desingularization.LogRegularModels.IsUnitIn ξ (∏ i, x i ^ a i) → a = 0)
    (hb : ∀ l, ∃ b : Fin n → ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (x'' l / ∏ j, x j ^ b j))
    (ha : ∀ i, ∃ m' : K, Desingularization.LogRegularModels.IsUnitIn ξ (x i / m') ∧ ∃ a : Fin m → ℕ, Desingularization.LogRegularModels.IsUnitIn z (m' / ∏ l, x'' l ^ a l)) :
    ∃ σ : Fin m ≃ Fin m, ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (x'' (σ i) / x (Fin.cast hnm i)) := by
  choose b hb using hb
  choose m' hm' a ha using ha
  have hc : ∀ i j, ∑ l, a i l * b l j = if i = j then 1 else 0 := by
    intro i
    set M' := ∏ l, x'' l ^ a i l with hM'
    set Y := ∏ j, x j ^ (∑ l, a i l * b l j) with hY
    have hY' : Y = ∏ l, (∏ j, x j ^ b l j) ^ a i l := by
      rw [hY]
      simp only [← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have h1 : Desingularization.LogRegularModels.IsUnitIn ξ (M' / Y) := by
      rw [hY', hM', ← Finset.prod_div_distrib]
      exact isUnitIn_prod _ _ fun l _ => by
        rw [← div_pow]
        exact isUnitIn_pow (hb l) _
    have hm'0 : m' i ≠ 0 := ne_zero_of_isUnitIn_div (hm' i)
    have hM'0 : M' ≠ 0 := ne_zero_of_isUnitIn_div (ha i)
    have h2 : Desingularization.LogRegularModels.IsUnitIn ξ (x i / Y) :=
      isUnitIn_div_trans (isUnitIn_div_trans (hm' i) (isUnitIn_mono hzξ (ha i)) hm'0) h1 hM'0
    have h3 : x i / Y = ∏ j, x j ^ (((if i = j then 1 else 0 : ℕ) : ℤ) -
        ((∑ l, a i l * b l j : ℕ) : ℤ)) := by
      simp only [zpow_sub₀ (hxne _), zpow_natCast]
      rw [Finset.prod_div_distrib, prod_pow_ite_eq x i]
    rw [h3] at h2
    have h4 := hexp _ h2
    intro j
    have := congrFun h4 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this.symm
  obtain ⟨f, hf, hfb⟩ := exists_injective_row_eq_single_of_mul_eq_id a b hc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hnm]⟩
  refine ⟨(finCongr hnm).trans (Equiv.ofBijective f hbij), fun i => ?_⟩
  simp only [Equiv.trans_apply, finCongr_apply, Equiv.ofBijective_apply]
  have := hb (f (Fin.cast hnm i))
  simp only [hfb] at this
  rwa [prod_pow_ite_eq] at this

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
