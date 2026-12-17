import Desingularization.SemistableReduction.LevelSubgroups.CofiniteNullSequences
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def monomialEval (q : σ → Polynomial P) (I : σ →₀ ℕ) : Polynomial P := I.prod fun ν e => q ν ^ e

lemma monomialEval_zero (q : σ → Polynomial P) : monomialEval q 0 = 1 := Finsupp.prod_zero_index

lemma monomialEval_add (q : σ → Polynomial P) (I J : σ →₀ ℕ) : monomialEval q (I + J) = monomialEval q I * monomialEval q J := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def CoeffNormLeOne (p : Polynomial P) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : Polynomial P) := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

lemma coeffNormLeOne_mul {p p' : Polynomial P} (h : CoeffNormLeOne p) (h' : CoeffNormLeOne p') : CoeffNormLeOne (p * p') := by
  intro n
  rw [Polynomial.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]
    exact mul_le_one₀ (h _) (norm_nonneg _) (h' _)

lemma coeffNormLeOne_pow {p : Polynomial P} (h : CoeffNormLeOne p) (e : ℕ) : CoeffNormLeOne (p ^ e) := by
  induction e with
  | zero => simpa using coeffNormLeOne_one
  | succ e ih =>
    rw [pow_succ]
    exact coeffNormLeOne_mul ih h

lemma coeffNormLeOne_monomialEval {q : σ → Polynomial P} (hq : ∀ ν, CoeffNormLeOne (q ν)) (I : σ →₀ ℕ) : CoeffNormLeOne (monomialEval q I) := by
  unfold monomialEval Finsupp.prod
  exact Finset.prod_induction _ CoeffNormLeOne (fun _ _ => coeffNormLeOne_mul) coeffNormLeOne_one fun ν _ => coeffNormLeOne_pow (hq ν) _

lemma coeff_zero_monomialEval (q : σ → Polynomial P) (I : σ →₀ ℕ) :
    (monomialEval q I).coeff 0 = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (q ν).coeff 0) I := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold monomialEval Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ν _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

noncomputable def substPowerSeriesCoeff (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) : P :=
  ∑' I, coeff I G * (monomialEval q I).coeff m

noncomputable def substPowerSeries (q : σ → Polynomial P) (G : MvPowerSeries σ P) : PowerSeries P :=
  PowerSeries.mk (substPowerSeriesCoeff q G)

lemma coeff_substPowerSeries (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) :
    PowerSeries.coeff m (substPowerSeries q G) = substPowerSeriesCoeff q G m := by
  simp [substPowerSeries]

variable {q : σ → Polynomial P} (hq : ∀ ν, CoeffNormLeOne (q ν))
include hq

lemma tendsToZeroCofinite_coeff_mul_coeff_monomialEval {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    TendsToZeroCofinite fun I => coeff I G * (monomialEval q I).coeff m :=
  tendsToZeroCofinite_mul_of_bounded hG fun I => coeffNormLeOne_monomialEval hq I m

variable [CompleteSpace P]

lemma summable_coeff_mul_coeff_monomialEval {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    Summable fun I => coeff I G * (monomialEval q I).coeff m :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_coeff_mul_coeff_monomialEval hq hG m)

lemma norm_substPowerSeriesCoeff_le {G : MvPowerSeries σ P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, ‖coeff I G‖ ≤ c)
    (m : ℕ) : ‖substPowerSeriesCoeff q G m‖ ≤ c :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hc fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffNormLeOne_monomialEval hq I m)).trans (h I)

lemma substPowerSeriesCoeff_add {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPowerSeriesCoeff q (G + H) m = substPowerSeriesCoeff q G m + substPowerSeriesCoeff q H m := by
  unfold substPowerSeriesCoeff
  simp only [map_add, add_mul]
  exact (summable_coeff_mul_coeff_monomialEval hq hG m).tsum_add (summable_coeff_mul_coeff_monomialEval hq hH m)

lemma substPowerSeriesCoeff_sub {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPowerSeriesCoeff q (G - H) m = substPowerSeriesCoeff q G m - substPowerSeriesCoeff q H m := by
  unfold substPowerSeriesCoeff
  simp only [map_sub, sub_mul]
  exact (summable_coeff_mul_coeff_monomialEval hq hG m).tsum_sub (summable_coeff_mul_coeff_monomialEval hq hH m)

lemma substPowerSeriesCoeff_smul (c : P) (G : MvPowerSeries σ P) (m : ℕ) :
    substPowerSeriesCoeff q (c • G) m = c * substPowerSeriesCoeff q G m := by
  unfold substPowerSeriesCoeff
  simp only [coeff_smul, mul_assoc]
  exact tsum_mul_left

lemma substPowerSeriesCoeff_C (c : P) (m : ℕ) : substPowerSeriesCoeff q (C c) m = PowerSeries.coeff m (PowerSeries.C c) := by
  classical
  unfold substPowerSeriesCoeff
  rw [tsum_eq_single 0]
  · rw [coeff_C, if_pos rfl, monomialEval_zero, Polynomial.coeff_one, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro I hI
    rw [coeff_C, if_neg hI, zero_mul]

lemma substPowerSeriesCoeff_zero_eq_evalAt (G : MvPowerSeries σ P) :
    substPowerSeriesCoeff q G 0 = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (q ν).coeff 0) G := by
  unfold substPowerSeriesCoeff
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  simp only [coeff_zero_monomialEval]

end

end Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
