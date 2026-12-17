import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorPolynomial
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [DecidableEq σ]

def CoeffsNormLeOne (f : MvPowerSeries σ E) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma coeffsNormLeOne_mul {f g : MvPowerSeries σ E} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := by
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : MvPowerSeries σ E) := by
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffsNormLeOne_pow {f : MvPowerSeries σ E} (hf : CoeffsNormLeOne f) (n : ℕ) : CoeffsNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih =>
    rw [pow_succ]
    exact coeffsNormLeOne_mul ih hf

lemma coeffsNormLeOne_prod {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ E) (h : ∀ i ∈ s, CoeffsNormLeOne (f i)) :
    CoeffsNormLeOne (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsNormLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsNormLeOne_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffsNormLeOne_C_add_X {c : E} (hc : ‖c‖ ≤ 1) (m : σ) : CoeffsNormLeOne (C c + X m : MvPowerSeries σ E) := by
  intro I
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hc]
end

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma coeff_mul_pow_char_pow (N : ℕ) (P Q : MvPowerSeries σ E) (J : σ →₀ ℕ)
    (hJ : ∀ i, J i < p ^ N) :
    coeff J (P * Q ^ p ^ N) = coeff J P * (constantCoeff Q) ^ p ^ N := by
  classical
  have : ExpChar E p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hQ : Q ^ p ^ N = MvPowerSeries.map (iterateFrobenius E p N)
      (MvPowerSeries.expand (p ^ N) (pow_ne_zero N hp0) Q) :=
    (MvPowerSeries.map_iterateFrobenius_expand p hp0 Q N).symm
  rw [coeff_mul, Finset.sum_eq_single (J, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      apply hne
      simp at hab
      simp [hab]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (Finsupp.ext h)
    have hbi : b i < p ^ N := lt_of_le_of_lt (by rw [← hab]; simp) (hJ i)
    have hnd : ¬ p ^ N ∣ b i := fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd hbi)
    rw [hQ, coeff_map, coeff_expand_of_not_dvd _ _ _ hnd, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero J)) h

variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma lt_pow_degree_succ (J : σ →₀ ℕ) (m : σ) : J m < p ^ (J.degree + 1) :=
  lt_of_le_of_lt (Finsupp.le_degree m J)
    (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.out.one_lt))

lemma coeff_taylorPolynomial_eq_of_lt (N N' : ℕ) (x : E) (J : σ →₀ ℕ) (hJ : ∀ m, J m < p ^ (N + 1))
    (hJ' : ∀ m, J m < p ^ (N' + 1)) : coeff J (taylorPolynomial u hu N x) = coeff J (taylorPolynomial u hu N' x) := by
  rcases le_total N N' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact coeff_taylorPolynomial_add_eq u hu N k x J hJ
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (coeff_taylorPolynomial_add_eq u hu N' k x J hJ').symm

noncomputable def taylorFun (x : E) : MvPowerSeries σ E := fun J => coeff J (taylorPolynomial u hu J.degree x)

lemma coeff_taylorFun (x : E) (J : σ →₀ ℕ) (N : ℕ) (hJ : ∀ m, J m < p ^ (N + 1)) :
    coeff J (taylorFun u hu x) = coeff J (taylorPolynomial u hu N x) :=
  coeff_taylorPolynomial_eq_of_lt u hu _ _ x J (lt_pow_degree_succ J) hJ

lemma coeff_taylorPolynomial (N : ℕ) (x : E) (J : σ →₀ ℕ) :
    coeff J (taylorPolynomial u hu N x) = ∑ I, coeff J (shiftedMonomial u fun m => (I m : ℕ)) * levelComponents u hu N x I ^ p ^ (N + 1) := by
  simp only [taylorPolynomial, map_sum, coeff_mul_C]

end Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap
