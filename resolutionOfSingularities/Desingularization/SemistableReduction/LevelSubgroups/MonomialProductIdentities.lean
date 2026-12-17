import Desingularization.SemistableReduction.LevelSubgroups.PrimePowerSupport
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

lemma cast_choose_add_prime_pow_mul (N J K L : ℕ) (hL : L < p ^ N) :
    (((J + p ^ N * K).choose L : ℕ) : R) = ((J.choose L : ℕ) : R) := by
  have hq0 : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hq : (Polynomial.X + 1 : Polynomial R) ^ (p ^ N * K) =
      Polynomial.expand R (p ^ N) ((Polynomial.X + 1) ^ K) := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, Polynomial.expand_X, map_one]
  rw [← Polynomial.coeff_X_add_one_pow, ← Polynomial.coeff_X_add_one_pow, pow_add, hq,
    Polynomial.coeff_mul, Finset.sum_eq_single (L, 0)]
  · rw [Polynomial.coeff_expand hq0]; simp [Polynomial.coeff_zero_eq_eval_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [Polynomial.coeff_expand hq0]
    have hb : b ≠ 0 := by
      rintro rfl; apply hne; simp only at hab; rw [← hab, add_zero]
    have hbL : b < p ^ N := by simp only at hab; omega
    rw [if_neg (fun hd => hb (Nat.eq_zero_of_dvd_of_lt hd hbL)), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

end

section
variable {p : ℕ} [Fact p.Prime] {σ : Type*} {R : Type*} [CommRing R] [CharP R p]

lemma coeff_mul_pow_prime_pow_of_lt (A B : MvPowerSeries σ R) (N : ℕ) (L : σ →₀ ℕ) (hL : ∀ s, L s < p ^ N) :
    coeff L (A * B ^ p ^ N) = coeff L A * (constantCoeff B) ^ p ^ N := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (L, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only at hab
    have hb : b ≠ 0 := by
      rintro rfl; apply hne; rw [← hab, add_zero]
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra hc; push Not at hc; exact hb (Finsupp.ext hc)
    have hbs : b s < p ^ N := by
      have := hL s; rw [← hab, Finsupp.add_apply] at this; omega
    rw [coeff_pow_prime_pow_eq_zero_of_not_dvd (p := p) B N (L := b) (i := s)
      (fun hd => hs (Nat.eq_zero_of_dvd_of_lt hd hbs)), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

end

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

lemma prod_monomial {ι : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i ∈ s, (monomial (f i) (a i) : MvPowerSeries σ R) = monomial (∑ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_eq_C_apply]
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, ih, monomial_mul_monomial, Finset.sum_insert hb, Finset.prod_insert hb]

lemma sum_single_eq_equivFunOnFinite_symm (κ : σ → ℕ) : (∑ i, Finsupp.single i (κ i)) = Finsupp.equivFunOnFinite.symm κ := by
  ext k; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma monomial_one_eq_prod_X_pow (J : σ →₀ ℕ) : (monomial J (1 : R)) = ∏ i, (X i : MvPowerSeries σ R) ^ (J i) := by
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one]
  congr 1
  rw [sum_single_eq_equivFunOnFinite_symm]; ext k; simp

lemma X_pow_mul_C (i : σ) (m : ℕ) (a : R) :
    (X i : MvPowerSeries σ R) ^ m * C a = monomial (Finsupp.single i m) a := by
  rw [X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]

lemma coeff_prod_C_add_X_pow (e : σ → R) (J L : σ →₀ ℕ) :
    coeff L (∏ i, (C (e i) + X i : MvPowerSeries σ R) ^ (J i)) =
      if L ≤ J then ∏ i, (e i ^ (J i - L i) * (((J i).choose (L i) : ℕ) : R)) else 0 := by
  classical
  have h1 : ∀ i, (C (e i) + X i : MvPowerSeries σ R) ^ (J i) =
      ∑ m ∈ Finset.range (J i + 1), monomial (Finsupp.single i m) (e i ^ (J i - m) * ((J i).choose m : R)) := by
    intro i
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_pow, ← map_natCast (C (σ := σ) (R := R)), mul_assoc, ← map_mul, X_pow_mul_C]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_monomial, sum_single_eq_equivFunOnFinite_symm, map_sum, coeff_monomial]
  have h2 : ∀ κ : σ → ℕ, (L = Finsupp.equivFunOnFinite.symm κ) ↔ (⇑L = κ) := by
    intro κ; constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp_rw [h2]
  rw [Finset.sum_ite_eq]
  congr 1
  apply propext
  rw [Fintype.mem_piFinset, Finsupp.le_def]
  simp [Nat.lt_add_one_iff]

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
