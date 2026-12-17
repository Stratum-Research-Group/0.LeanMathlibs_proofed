import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CompositionHom
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor

lemma prod_single_pow {σ R : Type*} [CommMonoid R] (a : σ → R) (s : σ) (b : ℕ) :
    ((Finsupp.single s b).prod fun s e => a s ^ e) = a s ^ b :=
  Finsupp.prod_single_index (pow_zero _)

section
variable {σ τ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_coeff_pow_le [DecidableEq τ] {f : MvPowerSeries τ E} {r : ℝ} (hr0 : 0 ≤ r)
    (hf : ∀ J, ‖coeff J f‖ ≤ r) (b : ℕ) (J : τ →₀ ℕ) : ‖coeff J (f ^ b)‖ ≤ r ^ b := by
  induction b generalizing J with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ b ih => rw [pow_succ, pow_succ]; exact norm_coeff_mul_le (pow_nonneg hr0 _) hr0 ih hf J

lemma norm_coeff_prod_le [DecidableEq τ] {a : σ → MvPowerSeries τ E} {r : ℝ} (hr0 : 0 ≤ r)
    (ha : ∀ s J, ‖coeff J (a s)‖ ≤ r) (d : σ →₀ ℕ) (J : τ →₀ ℕ) :
    ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ r ^ d.degree := by
  induction d using Finsupp.induction generalizing J with
  | zero =>
    rw [Finsupp.prod_zero_index, map_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | single_add s b f hs hb ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      prod_single_pow, map_add, Finsupp.degree_single, pow_add]
    exact norm_coeff_mul_le (pow_nonneg hr0 _) (pow_nonneg hr0 _) (norm_coeff_pow_le hr0 (ha s) b) ih J

lemma norm_coeff_subst_le [Finite σ] [DecidableEq τ] {a : σ → MvPowerSeries τ E} {r : ℝ}
    (hr0 : 0 ≤ r) (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s J, ‖coeff J (a s)‖ ≤ r)
    {f : MvPowerSeries σ E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖coeff d f‖ * r ^ d.degree ≤ C)
    (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ ≤ C := by
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
  intro d _
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_coeff_prod_le hr0 ha d J) (norm_nonneg _)).trans (hf d)

lemma constantCoeff_subst_of_zero [Finite σ] {a : σ → MvPowerSeries τ E}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ E) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero ha0
  have h1 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha0 (by simp)
  have h2 : subst a (C (constantCoeff f) : MvPowerSeries σ E) = C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, ← algebraMap_powerSeries, AlgHom.commutes, algebraMap_powerSeries]
  rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, h2, map_sub, constantCoeff_C,
    sub_eq_zero] at h1
  exact h1

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor
