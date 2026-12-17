import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.EvaluationMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

def PolynomialSubmodule (N : Subfield P) (p : Polynomial P) : Prop := ∀ n, p.coeff n ∈ N

lemma mem_of_bound {N : Subfield P} {q : σ → Polynomial P} (hq : ∀ ν, PolynomialSubmodule N (q ν)) (I : σ →₀ ℕ) :
    PolynomialSubmodule N (QuotientModule q I) := by
  have h1 : PolynomialSubmodule N 1 := fun n => by
    rw [Polynomial.coeff_one]
    split_ifs
    · exact N.one_mem
    · exact N.zero_mem
  have hmul : ∀ p p', PolynomialSubmodule N p → PolynomialSubmodule N p' → PolynomialSubmodule N (p * p') := fun p p' h h' n => by
    rw [Polynomial.coeff_mul]
    exact N.sum_mem fun x _ => N.mul_mem (h _) (h' _)
  have hpow : ∀ p, PolynomialSubmodule N p → ∀ e : ℕ, PolynomialSubmodule N (p ^ e) := fun p h e => by
    induction e with
    | zero => simpa using h1
    | succ e ih =>
      rw [pow_succ]
      exact hmul _ _ ih h
  unfold QuotientModule Finsupp.prod
  exact Finset.prod_induction _ (PolynomialSubmodule N) hmul h1 fun ν _ => hpow _ (hq ν) _

lemma map_mem {N : Subfield P} (hN : IsClosed (N : Set P)) {q : σ → Polynomial P}
    (hq : ∀ ν, PolynomialSubmodule N (q ν)) {G : MvPowerSeries σ P} (hG : ∀ I, coeff I G ∈ N) (m : ℕ) :
    evaluationMapRestrict q G m ∈ N :=
  tsum_mem_closed hN fun I => N.mul_mem (hG I) (mem_of_bound hq I m)

variable {q : σ → Polynomial P} (hq : ∀ ν, BoundedDegreePolynomials (q ν))
include hq
variable [CompleteSpace P]

lemma map_mul {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) (m : ℕ) :
    evaluationMapRestrict q (G * H) m = PowerSeries.coeff m (evaluationMap q G * evaluationMap q H) := by
  classical
  rw [PowerSeries.coeff_mul]
  simp only [coeff_psi]
  have e1 : ∀ x : ℕ × ℕ, evaluationMapRestrict q G x.1 * evaluationMapRestrict q H x.2 =
      ∑' K, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal K,
        (coeff y.1 G * (QuotientModule q y.1).coeff x.1) * (coeff y.2 H * (QuotientModule q y.2).coeff x.2) := fun x =>
    (summable_term hq hG x.1).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_term hq hH x.2)
      (null_summable (null_prod (null_term hq hG x.1) (null_term hq hH x.2)))
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  rw [← Summable.tsum_finsetSum]
  · unfold evaluationMapRestrict
    refine tsum_congr fun K => ?_
    rw [coeff_mul, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hK := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    rw [← hK, Q_add, Polynomial.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro x _
    exact summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun I => coeff I G * (QuotientModule q I).coeff x.1) (g := fun J => coeff J H * (QuotientModule q J).coeff x.2)
      (null_summable (null_prod (null_term hq hG x.1) (null_term hq hH x.2)))

lemma tendsto_map {G : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) :
    Filter.Tendsto (fun m => ‖evaluationMapRestrict q G m‖) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set S := (hG (δ / 2) (half_pos hδ)).toFinset
  refine ⟨S.sup (fun I => (QuotientModule q I).natDegree) + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine lt_of_le_of_lt (norm_tsum_le_of_le (half_pos hδ).le fun I => ?_) (half_lt_self hδ)
  by_cases hI : I ∈ S
  · have h1 : (QuotientModule q I).natDegree ≤ S.sup (fun I => (QuotientModule q I).natDegree) :=
      Finset.le_sup (f := fun I => (QuotientModule q I).natDegree) hI
    have : (QuotientModule q I).natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, mul_zero, norm_zero]
    positivity
  · have : ¬ (δ / 2 ≤ ‖coeff I G‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (p_le_Q hq I m)).trans (not_le.1 this).le

omit hq in
lemma bound_C {c : P} (hc : ‖c‖ ≤ 1) : BoundedDegreePolynomials (Polynomial.C c) := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
variable {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
include ha

lemma eval_eq_map (G : MvPowerSeries σ P) :
    evalAt a G = evaluationMapRestrict (fun ν => Polynomial.C (a ν)) G 0 := by
  rw [map_zero (fun ν => bound_C (ha ν))]
  simp

lemma eval_mul {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) :
    evalAt a (G * H) = evalAt a G * evalAt a H := by
  rw [eval_eq_map ha, eval_eq_map ha, eval_eq_map ha,
    map_mul (fun ν => bound_C (ha ν)) hG hH, PowerSeries.coeff_mul]
  simp [coeff_psi]

lemma eval_add {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) :
    evalAt a (G + H) = evalAt a G + evalAt a H := by
  rw [eval_eq_map ha, eval_eq_map ha, eval_eq_map ha,
    map_add (fun ν => bound_C (ha ν)) hG hH]

lemma eval_sub {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) :
    evalAt a (G - H) = evalAt a G - evalAt a H := by
  rw [eval_eq_map ha, eval_eq_map ha, eval_eq_map ha,
    map_sub (fun ν => bound_C (ha ν)) hG hH]

lemma eval_smul (c : P) (G : MvPowerSeries σ P) : evalAt a (c • G) = c * evalAt a G := by
  rw [eval_eq_map ha, eval_eq_map ha, map_smul (fun ν => bound_C (ha ν))]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
