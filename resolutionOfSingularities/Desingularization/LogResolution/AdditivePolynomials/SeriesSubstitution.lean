import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def substMonomial (q : σ → Polynomial P) (I : σ →₀ ℕ) : Polynomial P := I.prod fun ν e => q ν ^ e

lemma substMonomial_zero (q : σ → Polynomial P) : substMonomial q 0 = 1 := Finsupp.prod_zero_index

lemma substMonomial_add (q : σ → Polynomial P) (I J : σ →₀ ℕ) : substMonomial q (I + J) = substMonomial q I * substMonomial q J := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def CoeffsNormLeOne (p : Polynomial P) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : Polynomial P) := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

lemma coeffsNormLeOne_mul {p p' : Polynomial P} (h : CoeffsNormLeOne p) (h' : CoeffsNormLeOne p') : CoeffsNormLeOne (p * p') := by
  intro n
  rw [Polynomial.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]
    exact mul_le_one₀ (h _) (norm_nonneg _) (h' _)

lemma coeffsNormLeOne_pow {p : Polynomial P} (h : CoeffsNormLeOne p) (e : ℕ) : CoeffsNormLeOne (p ^ e) := by
  induction e with
  | zero => simpa using coeffsNormLeOne_one
  | succ e ih =>
    rw [pow_succ]
    exact coeffsNormLeOne_mul ih h

lemma coeffsNormLeOne_substMonomial {q : σ → Polynomial P} (hq : ∀ ν, CoeffsNormLeOne (q ν)) (I : σ →₀ ℕ) : CoeffsNormLeOne (substMonomial q I) := by
  unfold substMonomial Finsupp.prod
  exact Finset.prod_induction _ CoeffsNormLeOne (fun _ _ => coeffsNormLeOne_mul) coeffsNormLeOne_one fun ν _ => coeffsNormLeOne_pow (hq ν) _

lemma coeff_zero_substMonomial (q : σ → Polynomial P) (I : σ →₀ ℕ) :
    (substMonomial q I).coeff 0 = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (q ν).coeff 0) I := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold substMonomial Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ν _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

noncomputable def substPolynomialsCoeff (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) : P :=
  ∑' I, coeff I G * (substMonomial q I).coeff m

noncomputable def substPolynomials (q : σ → Polynomial P) (G : MvPowerSeries σ P) : PowerSeries P :=
  PowerSeries.mk (substPolynomialsCoeff q G)

lemma coeff_substPolynomials (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) :
    PowerSeries.coeff m (substPolynomials q G) = substPolynomialsCoeff q G m := by
  simp [substPolynomials]

variable {q : σ → Polynomial P} (hq : ∀ ν, CoeffsNormLeOne (q ν))
include hq

lemma tendsToZeroCofinite_coeff_mul_coeff_substMonomial {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    TendsToZeroCofinite fun I => coeff I G * (substMonomial q I).coeff m :=
  tendsToZeroCofinite_mul_of_norm_le hG fun I => coeffsNormLeOne_substMonomial hq I m

variable [CompleteSpace P]

lemma summable_coeff_mul_coeff_substMonomial {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    Summable fun I => coeff I G * (substMonomial q I).coeff m :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hG m)

lemma norm_substPolynomialsCoeff_le {G : MvPowerSeries σ P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, ‖coeff I G‖ ≤ c)
    (m : ℕ) : ‖substPolynomialsCoeff q G m‖ ≤ c :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hc fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_substMonomial hq I m)).trans (h I)

lemma substPolynomialsCoeff_add {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPolynomialsCoeff q (G + H) m = substPolynomialsCoeff q G m + substPolynomialsCoeff q H m := by
  unfold substPolynomialsCoeff
  simp only [map_add, add_mul]
  exact (summable_coeff_mul_coeff_substMonomial hq hG m).tsum_add (summable_coeff_mul_coeff_substMonomial hq hH m)

lemma substPolynomialsCoeff_sub {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPolynomialsCoeff q (G - H) m = substPolynomialsCoeff q G m - substPolynomialsCoeff q H m := by
  unfold substPolynomialsCoeff
  simp only [map_sub, sub_mul]
  exact (summable_coeff_mul_coeff_substMonomial hq hG m).tsum_sub (summable_coeff_mul_coeff_substMonomial hq hH m)

lemma substPolynomialsCoeff_smul (c : P) (G : MvPowerSeries σ P) (m : ℕ) :
    substPolynomialsCoeff q (c • G) m = c * substPolynomialsCoeff q G m := by
  unfold substPolynomialsCoeff
  simp only [coeff_smul, mul_assoc]
  exact tsum_mul_left

lemma substPolynomialsCoeff_C (c : P) (m : ℕ) : substPolynomialsCoeff q (C c) m = PowerSeries.coeff m (PowerSeries.C c) := by
  classical
  unfold substPolynomialsCoeff
  rw [tsum_eq_single 0]
  · rw [coeff_C, if_pos rfl, substMonomial_zero, Polynomial.coeff_one, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro I hI
    rw [coeff_C, if_neg hI, zero_mul]

lemma substPolynomialsCoeff_zero_eq_evalTsum (G : MvPowerSeries σ P) :
    substPolynomialsCoeff q G 0 = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (q ν).coeff 0) G := by
  unfold substPolynomialsCoeff
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  simp only [coeff_zero_substMonomial]

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
