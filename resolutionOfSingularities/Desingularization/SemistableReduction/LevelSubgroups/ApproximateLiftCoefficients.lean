import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionMultiplicativity
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_lt_one_trans {x y z : P} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h1 h2)

lemma norm_mul_sub_mul_lt_one {x x' y y' : P} (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (h1 : ‖x - x'‖ < 1)
    (h2 : ‖y - y'‖ < 1) : ‖x * y - x' * y'‖ < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖x‖ * ‖y - y'‖ ≤ 1 * ‖y - y'‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  · rw [norm_mul]
    calc ‖x - x'‖ * ‖y'‖ ≤ ‖x - x'‖ * 1 := mul_le_mul_of_nonneg_left hy' (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

lemma norm_sum_sub_sum_lt_one {ι : Type*} (s : Finset ι) (f g : ι → P) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ < 1 := by
  rw [← Finset.sum_sub_distrib]; exact norm_sum_lt_one s _ h

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {C : Subring P}
  {D : ℕ → C → C}

def ApproximatesLiftCoeffs (D : ℕ → C → C) (x : C) (p : Polynomial P) : Prop :=
  ‖(x : P)‖ ≤ 1 ∧ CoeffNormLeOne p ∧ ∀ m, ‖p.coeff m - (D m x : P)‖ < 1

variable (hD : IsLiftOfGaAction K' C D)
include hD

lemma approximatesLiftCoeffs_one : ApproximatesLiftCoeffs D 1 1 := by
  refine ⟨by simp, coeffNormLeOne_one, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hD.zero]; simp
  · rw [Polynomial.coeff_one, if_neg hm.ne', zero_sub, norm_neg]
    exact hD.base m 1 hm (by simpa using K'.one_mem) (by simp)

lemma approximatesLiftCoeffs_mul {x y : C} {p p' : Polynomial P} (h : ApproximatesLiftCoeffs D x p) (h' : ApproximatesLiftCoeffs D y p') :
    ApproximatesLiftCoeffs D (x * y) (p * p') := by
  obtain ⟨hx, hp, hxp⟩ := h
  obtain ⟨hy, hp', hyp⟩ := h'
  refine ⟨by rw [Subring.coe_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy,
    coeffNormLeOne_mul hp hp', fun m => ?_⟩
  have h1 := hD.mul m x y hx hy
  push_cast at h1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * p'.coeff j)]
  refine norm_sub_lt_one_trans (y := ∑ i ∈ Finset.range (m + 1), (D i x : P) * (D (m - i) y : P)) ?_ ?_
  · exact norm_sum_sub_sum_lt_one _ _ _ fun i _ => norm_mul_sub_mul_lt_one (hp i) (hD.le _ _ hy).1 (hxp i) (hyp _)
  · rw [← norm_neg, neg_sub]; exact h1

lemma approximatesLiftCoeffs_pow {x : C} {p : Polynomial P} (h : ApproximatesLiftCoeffs D x p) (e : ℕ) : ApproximatesLiftCoeffs D (x ^ e) (p ^ e) := by
  induction e with
  | zero => simpa using approximatesLiftCoeffs_one hD
  | succ e ih => rw [pow_succ, pow_succ]; exact approximatesLiftCoeffs_mul hD ih h

lemma approximatesLiftCoeffs_monomialEval {σ : Type} {aC : σ → C} {q : σ → Polynomial P} (h : ∀ ν, ApproximatesLiftCoeffs D (aC ν) (q ν))
    (I : σ →₀ ℕ) : ApproximatesLiftCoeffs D (I.prod fun ν e => aC ν ^ e) (monomialEval q I) := by
  classical
  unfold monomialEval Finsupp.prod
  induction I.support using Finset.induction_on with
  | empty => simpa using approximatesLiftCoeffs_one hD
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact approximatesLiftCoeffs_mul hD (approximatesLiftCoeffs_pow hD (h b) _) ih

lemma norm_map_sum_sub_sum_lt_one (m : ℕ) {ι : Type*} (s : Finset ι) (f : ι → C) (hf : ∀ i ∈ s, ‖(f i : P)‖ ≤ 1) :
    ‖(D m (∑ i ∈ s, f i) : P) - ∑ i ∈ s, (D m (f i) : P)‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    exact (hD.le m 0 (by simp)).2 (by simp)
  | insert b s hb ih =>
    have hs : ‖((∑ i ∈ s, f i : C) : P)‖ ≤ 1 := by
      push_cast
      exact norm_sum_le_one _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := hD.add m (f b) (∑ i ∈ s, f i) (hf b (Finset.mem_insert_self _ _)) hs
    push_cast at h1
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    refine norm_sub_lt_one_trans (y := (D m (f b) : P) + (D m (∑ i ∈ s, f i) : P)) (by rwa [sub_add_eq_sub_sub]) ?_
    rw [add_sub_add_left_eq_sub]
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma norm_map_const_mul_sub_mul_lt_one (m : ℕ) (g x : C) (hg : (g : P) ∈ K') (hg1 : ‖(g : P)‖ ≤ 1) (hx : ‖(x : P)‖ ≤ 1) :
    ‖(D m (g * x) : P) - (g : P) * (D m x : P)‖ < 1 := by
  have h1 := hD.mul m g x hg1 hx
  push_cast at h1
  refine norm_sub_lt_one_trans h1 ?_
  rw [Finset.sum_range_succ', hD.zero, Nat.sub_zero, add_sub_cancel_right]
  exact norm_sum_lt_one _ _ fun i _ => by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
      (hD.base (i + 1) g (Nat.succ_pos i) hg hg1) (hD.le _ _ hx).1

end

end Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
