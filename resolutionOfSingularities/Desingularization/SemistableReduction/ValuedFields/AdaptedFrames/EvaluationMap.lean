import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def QuotientModule (q : σ → Polynomial P) (I : σ →₀ ℕ) : Polynomial P := I.prod fun ν e => q ν ^ e

lemma quotientModule_zero (q : σ → Polynomial P) : QuotientModule q 0 = 1 := Finsupp.prod_zero_index

lemma Q_add (q : σ → Polynomial P) (I J : σ →₀ ℕ) : QuotientModule q (I + J) = QuotientModule q I * QuotientModule q J := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def BoundedDegreePolynomials (p : Polynomial P) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1

lemma bound_one : BoundedDegreePolynomials (1 : Polynomial P) := by
  intro n; rw [Polynomial.coeff_one]; split_ifs <;> simp

lemma bound_mul {p p' : Polynomial P} (h : BoundedDegreePolynomials p) (h' : BoundedDegreePolynomials p') : BoundedDegreePolynomials (p * p') := by
  intro n
  rw [Polynomial.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (h _) (norm_nonneg _) (h' _)

lemma bound_pow {p : Polynomial P} (h : BoundedDegreePolynomials p) (e : ℕ) : BoundedDegreePolynomials (p ^ e) := by
  induction e with
  | zero => simpa using bound_one
  | succ e ih => rw [pow_succ]; exact bound_mul ih h

lemma p_le_Q {q : σ → Polynomial P} (hq : ∀ ν, BoundedDegreePolynomials (q ν)) (I : σ →₀ ℕ) : BoundedDegreePolynomials (QuotientModule q I) := by
  unfold QuotientModule Finsupp.prod
  exact Finset.prod_induction _ BoundedDegreePolynomials (fun _ _ => bound_mul) bound_one fun ν _ => bound_pow (hq ν) _

lemma Q_coeff_zero (q : σ → Polynomial P) (I : σ →₀ ℕ) :
    (QuotientModule q I).coeff 0 = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun ν => (q ν).coeff 0) I := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold QuotientModule Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ν _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

noncomputable def evaluationMapRestrict (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) : P :=
  ∑' I, coeff I G * (QuotientModule q I).coeff m

noncomputable def evaluationMap (q : σ → Polynomial P) (G : MvPowerSeries σ P) : PowerSeries P :=
  PowerSeries.mk (evaluationMapRestrict q G)

lemma coeff_psi (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) :
    PowerSeries.coeff m (evaluationMap q G) = evaluationMapRestrict q G m := by
  simp [evaluationMap]

variable {q : σ → Polynomial P} (hq : ∀ ν, BoundedDegreePolynomials (q ν))
include hq

lemma null_term {G : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (m : ℕ) :
    IsNull fun I => coeff I G * (QuotientModule q I).coeff m :=
  null_mul_bounded hG fun I => p_le_Q hq I m

variable [CompleteSpace P]

lemma summable_term {G : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (m : ℕ) :
    Summable fun I => coeff I G * (QuotientModule q I).coeff m :=
  null_summable (null_term hq hG m)

lemma norm_psi_C_le {G : MvPowerSeries σ P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, ‖coeff I G‖ ≤ c)
    (m : ℕ) : ‖evaluationMapRestrict q G m‖ ≤ c :=
  norm_tsum_le_of_le hc fun I => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (p_le_Q hq I m)).trans (h I)

lemma map_add {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) (m : ℕ) :
    evaluationMapRestrict q (G + H) m = evaluationMapRestrict q G m + evaluationMapRestrict q H m := by
  unfold evaluationMapRestrict
  simp only [_root_.map_add, add_mul]
  exact (summable_term hq hG m).tsum_add (summable_term hq hH m)

lemma map_sub {G H : MvPowerSeries σ P} (hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted G) (hH : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H) (m : ℕ) :
    evaluationMapRestrict q (G - H) m = evaluationMapRestrict q G m - evaluationMapRestrict q H m := by
  unfold evaluationMapRestrict
  simp only [_root_.map_sub, sub_mul]
  exact (summable_term hq hG m).tsum_sub (summable_term hq hH m)

lemma map_smul (c : P) (G : MvPowerSeries σ P) (m : ℕ) :
    evaluationMapRestrict q (c • G) m = c * evaluationMapRestrict q G m := by
  unfold evaluationMapRestrict
  simp only [coeff_smul, mul_assoc]
  exact tsum_mul_left

lemma map_C (c : P) (m : ℕ) : evaluationMapRestrict q (C c) m = PowerSeries.coeff m (PowerSeries.C c) := by
  classical
  unfold evaluationMapRestrict
  rw [tsum_eq_single 0]
  · rw [coeff_C, if_pos rfl, quotientModule_zero, Polynomial.coeff_one, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro I hI; rw [coeff_C, if_neg hI, zero_mul]

lemma map_zero (G : MvPowerSeries σ P) :
    evaluationMapRestrict q G 0 = evalAt (fun ν => (q ν).coeff 0) G := by
  unfold evaluationMapRestrict; rw [eval_eq_tsum]; simp only [Q_coeff_zero]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
