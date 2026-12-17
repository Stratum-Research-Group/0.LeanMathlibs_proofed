import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansionUniqueness
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [DecidableEq σ]

def IntegralityCondition (f : MvPowerSeries σ E) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma coeffMap_mul {f g : MvPowerSeries σ E} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) := by
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffMap_one : IntegralityCondition (1 : MvPowerSeries σ E) := by
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffMap_pow {f : MvPowerSeries σ E} (hf : IntegralityCondition f) (n : ℕ) : IntegralityCondition (f ^ n) := by
  induction n with
  | zero => simpa using coeffMap_one
  | succ n ih =>
    rw [pow_succ]
    exact coeffMap_mul ih hf

lemma coeffMap_prod {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ E) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffMap_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffMap_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffMap_C_mul_X {c : E} (hc : ‖c‖ ≤ 1) (m : σ) : IntegralityCondition (C c + X m : MvPowerSeries σ E) := by
  intro I
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hc]
end

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma coeff_mul_pow_ringChar (N : ℕ) (P Q : MvPowerSeries σ E) (J : σ →₀ ℕ)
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

variable (u : σ → E) (hu : IsOrthogonalBasis p u)

lemma level_lt (J : σ →₀ ℕ) (m : σ) : J m < p ^ (J.degree + 1) :=
  lt_of_le_of_lt (Finsupp.le_degree m J)
    (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.out.one_lt))

lemma map_compatible_comp (N N' : ℕ) (x : E) (J : σ →₀ ℕ) (hJ : ∀ m, J m < p ^ (N + 1))
    (hJ' : ∀ m, J m < p ^ (N' + 1)) : coeff J (tau u hu N x) = coeff J (tau u hu N' x) := by
  rcases le_total N N' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact map_compatible u hu N k x J hJ
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (map_compatible u hu N' k x J hJ').symm

noncomputable def taylorPolynomial (x : E) : MvPowerSeries σ E := fun J => coeff J (tau u hu J.degree x)

lemma coeff_taylor (x : E) (J : σ →₀ ℕ) (N : ℕ) (hJ : ∀ m, J m < p ^ (N + 1)) :
    coeff J (taylorPolynomial u hu x) = coeff J (tau u hu N x) :=
  map_compatible_comp u hu _ _ x J (level_lt J) hJ

lemma coeff_translate (N : ℕ) (x : E) (J : σ →₀ ℕ) :
    coeff J (tau u hu N x) = ∑ I, coeff J (PowerIndex u fun m => (I m : ℕ)) * decomposition u hu N x I ^ p ^ (N + 1) := by
  simp only [tau, map_sum, coeff_mul_C]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness
