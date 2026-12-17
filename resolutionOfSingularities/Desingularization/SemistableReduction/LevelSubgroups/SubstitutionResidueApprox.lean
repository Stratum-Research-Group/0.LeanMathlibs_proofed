import Desingularization.SemistableReduction.LevelSubgroups.ApproximateLiftCoefficients
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {C : Subring P} {D : ℕ → C → C}

lemma coe_finsuppProd_pow {σ : Type} (aC : σ → C) (I : σ →₀ ℕ) :
    (((I.prod fun ν e => aC ν ^ e : C)) : P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  push_cast
  rfl

theorem norm_substPowerSeriesCoeff_sub_lt_one (hD : IsLiftOfGaAction K' C D) (hKC : K'.toSubring ≤ C) {σ : Type} {aC : σ → C}
    {q : σ → Polynomial P} (hq : ∀ ν, ApproximatesLiftCoeffs D (aC ν) (q ν)) {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (hGK : ∀ I, coeff I G ∈ K' ∧ ‖coeff I G‖ ≤ 1) (y : C)
    (hy : (y : P) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (aC ν : P)) G) (m : ℕ) :
    ‖substPowerSeriesCoeff q G m - (D m y : P)‖ < 1 := by
  classical
  have hqle : ∀ ν, CoeffNormLeOne (q ν) := fun ν => (hq ν).2.1
  set S := (hG (1 / 2) (by norm_num)).toFinset
  have hout : ∀ I ∉ S, ‖coeff I G‖ ≤ 1 / 2 := fun I hI => by
    have : ¬ (1 / 2 ≤ ‖coeff I G‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact (not_le.1 this).le
  let gC : (σ →₀ ℕ) → C := fun I => ⟨coeff I G, hKC (hGK I).1⟩
  let mC : (σ →₀ ℕ) → C := fun I => I.prod fun ν e => aC ν ^ e
  have hmC : ∀ I, ApproximatesLiftCoeffs D (mC I) (monomialEval q I) := approximatesLiftCoeffs_monomialEval hD hq
  have hmono : ∀ I, ((mC I : C) : P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := coe_finsuppProd_pow aC
  have hmle : ∀ I, ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I‖ ≤ 1 := fun I => hmono I ▸ (hmC I).1
  let T : C := ∑ I ∈ S, gC I * mC I
  have hT : (T : P) = ∑ I ∈ S, coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := by
    simp only [T]; push_cast
    exact Finset.sum_congr rfl fun I _ => by rw [hmono]
  have hgm : ∀ I, ‖coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I‖ ≤ 1 := fun I => by
    rw [norm_mul]; exact mul_le_one₀ (hGK I).2 (norm_nonneg _) (hmle I)
  have h1 : ‖(y : P) - T‖ ≤ 1 / 2 := by
    rw [hy, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine norm_tsum_sub_sum_le (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_bounded hG hmle)) S (by norm_num) ?_
    intro I hI
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hmle I)).trans (hout I hI)
  have h2 : ‖substPowerSeriesCoeff q G m - ∑ I ∈ S, coeff I G * (monomialEval q I).coeff m‖ < 1 := by
    refine lt_of_le_of_lt (norm_tsum_sub_sum_le (summable_coeff_mul_coeff_monomialEval hqle hG m) S (c := 1 / 2) (by norm_num) ?_)
      (by norm_num)
    intro I hI
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (coeffNormLeOne_monomialEval hqle I m)).trans (hout I hI)
  have hTn : ‖(T : P)‖ ≤ 1 := by rw [hT]; exact norm_sum_le_one _ _ fun I _ => hgm I
  have hyT : ‖((y - T : C) : P)‖ ≤ 1 / 2 := by push_cast; exact h1
  have h3 : ‖(D m T : P) - (D m y : P)‖ < 1 := by
    have ha := hD.add m T (y - T) hTn (hyT.trans (by norm_num))
    rw [add_sub_cancel] at ha
    have hb := (hD.le m (y - T) (hyT.trans (by norm_num))).2 (hyT.trans_lt (by norm_num))
    push_cast at ha
    have e : (D m T : P) - (D m y : P) =
        -((D m y : P) - (D m T : P) - (D m (y - T) : P)) + -(D m (y - T) : P) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_neg]; exact ha
    · rw [norm_neg]; exact hb
  have hterm : ∀ I, ‖((gC I * mC I : C) : P)‖ ≤ 1 := fun I => by
    push_cast; simp only [gC]; rw [hmono]; exact hgm I
  have h4 := norm_map_sum_sub_sum_lt_one hD m S (fun I => gC I * mC I) fun I _ => hterm I
  have h5 : ‖∑ I ∈ S, coeff I G * (monomialEval q I).coeff m - ∑ I ∈ S, (D m (gC I * mC I) : P)‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun I _ => ?_
    have hv := norm_map_const_mul_sub_mul_lt_one hD m (gC I) (mC I) (hGK I).1 (hGK I).2 (hmC I).1
    have hvi : ‖coeff I G * (monomialEval q I).coeff m - coeff I G * (D m (mC I) : P)‖ < 1 := by
      rw [← mul_sub, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hGK I).2) ((hmC I).2.2 m)
    refine norm_sub_lt_one_trans hvi ?_
    rw [← norm_neg, neg_sub]; exact hv
  exact norm_sub_lt_one_trans h2 (norm_sub_lt_one_trans h5 (norm_sub_lt_one_trans (by rw [← norm_neg, neg_sub]; exact h4) h3))

end

end Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation
