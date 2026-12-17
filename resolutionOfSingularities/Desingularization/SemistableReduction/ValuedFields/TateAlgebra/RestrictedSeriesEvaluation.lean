import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TateAlgebra
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesBounds
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F]
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def monomialRing (w : σ → R) (I : σ →₀ ℕ) : R := I.prod fun a n => w a ^ n

noncomputable def evalRing (φ : F →+* R) (w : σ → R) (c : MvPowerSeries σ F) : R :=
  ∑' I, φ (coeff I c) * monomialRing w I

lemma restrictedMonomial_add (w : σ → R) (I J : σ →₀ ℕ) : monomialRing w (I + J) = monomialRing w I * monomialRing w J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma norm_pow_le_one_of_norm_le_one (h1 : ‖(1 : R)‖ ≤ 1) {x : R} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    calc ‖x ^ n * x‖ ≤ ‖x ^ n‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hx (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma norm_finset_prod_le_one (h1 : ‖(1 : R)‖ ≤ 1) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    calc ‖f b * ∏ i ∈ s, f i‖ ≤ ‖f b‖ * ‖∏ i ∈ s, f i‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hf b (Finset.mem_insert_self _ _))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma norm_restrictedMonomial_le (h1 : ‖(1 : R)‖ ≤ 1) {w : σ → R} (hw : ∀ a, ‖w a‖ ≤ 1) (I : σ →₀ ℕ) :
    ‖monomialRing w I‖ ≤ 1 :=
  norm_finset_prod_le_one h1 _ _ fun a _ => norm_pow_le_one_of_norm_le_one h1 (hw a) _

lemma norm_tsum_le_of_isRestricted {ι : Type*} {t : ι → R} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖t i‖ ≤ C) :
    ‖∑' i, t i‖ ≤ C := by
  classical
  by_cases hs : Summable t
  · have hcl : IsClosed {x : R | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
    exact hcl.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hC

lemma summable_of_isRestricted [CompleteSpace R] {ι : Type*} {t : ι → R}
    (h : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖t i‖}.Finite) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  simpa [dist_zero_right, not_lt] using h ε hε

variable {φ : F →+* R} {w : σ → R}

lemma evalRestricted_coe (Q : MvPolynomial σ F) :
    evalRing φ w (Q : MvPowerSeries σ F) = MvPolynomial.eval₂ φ w Q := by
  classical
  unfold evalRing
  rw [tsum_eq_sum (s := Q.support)]
  · simp only [MvPolynomial.coeff_coe, MvPolynomial.eval₂_eq, monomialRing, Finsupp.prod]
  · intro I hI
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, _root_.map_zero, zero_mul]

lemma isRestricted_coe (Q : MvPolynomial σ F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (Q : MvPowerSeries σ F) := by
  intro ε hε
  apply Q.support.finite_toSet.subset
  intro I hI
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

lemma evalRestricted_zero : evalRing φ w (0 : MvPowerSeries σ F) = 0 := by simp [evalRing]

variable (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
include hφ h1 hw

lemma norm_term_le (c : F) (I : σ →₀ ℕ) : ‖φ c * monomialRing w I‖ ≤ ‖c‖ :=
  calc ‖φ c * monomialRing w I‖ ≤ ‖φ c‖ * ‖monomialRing w I‖ := norm_mul_le _ _
    _ ≤ ‖c‖ * 1 := mul_le_mul (hφ c) (norm_restrictedMonomial_le h1 hw I) (norm_nonneg _) (norm_nonneg _)
    _ = ‖c‖ := mul_one _

lemma hasSum_evalRestricted [CompleteSpace R] {c : MvPowerSeries σ F} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    HasSum (fun I => φ (coeff I c) * monomialRing w I) (evalRing φ w c) := by
  apply Summable.hasSum
  apply summable_of_isRestricted
  intro ε hε
  apply (hc ε hε).subset
  intro I hI
  exact le_trans hI (norm_term_le hφ h1 hw _ _)

lemma norm_evalRestricted_le {c : MvPowerSeries σ F} {C : ℝ} (hC : 0 ≤ C) (h : ∀ I, ‖coeff I c‖ ≤ C) :
    ‖evalRing φ w c‖ ≤ C :=
  norm_tsum_le_of_isRestricted hC fun I => (norm_term_le hφ h1 hw _ _).trans (h I)

lemma norm_eval₂_le (Q : MvPolynomial σ F) :
    ‖MvPolynomial.eval₂ φ w Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ := by
  rw [MvPolynomial.eval₂_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  exact norm_term_le hφ h1 hw (Q.coeff d) d

lemma eval_add [CompleteSpace R] {a b : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted b) :
    evalRing φ w (a + b) = evalRing φ w a + evalRing φ w b := by
  have := (hasSum_evalRestricted hφ h1 hw ha).add (hasSum_evalRestricted hφ h1 hw hb)
  rw [← this.tsum_eq]; unfold evalRing
  congr 1; ext I; simp [add_mul]

lemma evalRestricted_neg [CompleteSpace R] {a : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) :
    evalRing φ w (-a) = - evalRing φ w a := by
  have := (hasSum_evalRestricted hφ h1 hw ha).neg
  rw [← this.tsum_eq]; unfold evalRing
  congr 1; ext I; simp [neg_mul]

lemma evalRestricted_sub [CompleteSpace R] {a b : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted b) :
    evalRing φ w (a - b) = evalRing φ w a - evalRing φ w b := by
  rw [sub_eq_add_neg, eval_add hφ h1 hw ha (isRestricted_neg hb), evalRestricted_neg hφ h1 hw hb, ← sub_eq_add_neg]

lemma evalRestricted_sum [CompleteSpace R] {ι : Type*} (s : Finset ι) (a : ι → MvPowerSeries σ F)
    (ha : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (a i)) : evalRing φ w (∑ i ∈ s, a i) = ∑ i ∈ s, evalRing φ w (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRestricted_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      eval_add hφ h1 hw (ha b (Finset.mem_insert_self _ _))
        (isRestricted_sum s a fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

lemma evalRestricted_mul [CompleteSpace R] {a b : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted b) :
    evalRing φ w (a * b) = evalRing φ w a * evalRing φ w b := by
  classical
  have hfa := hasSum_evalRestricted hφ h1 hw ha
  have hfb := hasSum_evalRestricted hφ h1 hw hb
  have hprod : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
      (φ (coeff x.1 a) * monomialRing w x.1) * (φ (coeff x.2 b) * monomialRing w x.2) := by
    apply summable_of_isRestricted
    intro ε hε
    apply (null_prod (f := fun I => coeff I a) (g := fun I => coeff I b) ha hb ε hε).subset
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine le_trans hx ?_
    calc _ ≤ ‖φ (coeff x.1 a) * monomialRing w x.1‖ * ‖φ (coeff x.2 b) * monomialRing w x.2‖ := norm_mul_le _ _
      _ ≤ ‖coeff x.1 a‖ * ‖coeff x.2 b‖ := mul_le_mul (norm_term_le hφ h1 hw _ _)
          (norm_term_le hφ h1 hw _ _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖coeff x.1 a * coeff x.2 b‖ := (norm_mul _ _).symm
  rw [← hfa.tsum_eq, ← hfb.tsum_eq,
    hfa.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hfb.summable hprod]
  unfold evalRing
  congr 1; ext n
  rw [coeff_mul, _root_.map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, restrictedMonomial_add, _root_.map_mul]; ring

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
