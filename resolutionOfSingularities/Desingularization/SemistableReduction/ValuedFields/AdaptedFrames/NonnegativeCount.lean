import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResiduePolynomial
open scoped NNReal Cardinal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine Desingularization.SemistableReduction.RegularModels.AnalyticFrame.RestrictedSeriesEvaluation

theorem count_nonneg {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : tateAlgebra.{u}) : countNonneg k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt G φ hφ hKb hη y hy1 m hm
  classical
  have : CompleteSpace P := isComplete_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  have hGA := exists_root_extension_of_isComplete (k := k) hT K P v η j U hv G
  have hext := hGA.2.2.2.2.2.1
  obtain ⟨cK, hcK1, hcK⟩ := hKb
  obtain ⟨cη, hcη1, hcη⟩ := hη
  obtain ⟨S, hS, hSz⟩ := hCnt
  obtain ⟨Ψ, hΨ⟩ := approximation_spec U.aff (y : P) (G.le y.2) hy1
  have key : ∀ t : P, ‖t‖ ≤ 1 → ∃ z ∈ S, ‖RestrictedSeriesEvaluation.eval (φ y) t - Ψ z‖ < 1 := by
    intro t ht
    have hgood : IsGoodReduction G.ι.fieldRange G.C (extension φ hφ ht) := by
      refine ⟨norm_monomial_le φ hφ ht, max cK 0, max_lt hcK1 one_pos, fun u hu => ?_⟩
      exact norm_monomial_sub_le φ hφ ht (le_max_right _ _) u fun n hn =>
        (hcK u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨x', hx'g, hx'e⟩ := hext _ hgood
    have hnear : AdditiveCurves.IsNear (fun g => η g) (fun g => x' ⟨η g, U.hL g⟩) := by
      refine ⟨max cη 0, max_lt hcη1 one_pos, fun g => ?_⟩
      have e1 : x' ⟨η g, U.hL g⟩ = extension φ hφ ht ⟨η g, G.hL g⟩ := hx'e ⟨η g, G.hL g⟩
      show ‖x' ⟨η g, U.hL g⟩ - η g‖ ≤ max cη 0 * ‖η g‖
      rw [e1]
      exact norm_monomial_sub_le φ hφ ht (le_max_right _ _) ⟨η g, G.hL g⟩ fun n hn =>
        (hcη ⟨η g, G.hL g⟩ ⟨g, rfl⟩ n hn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨z, hzS, hz⟩ := hSz x' hx'g hnear
    refine ⟨z, hzS, ?_⟩
    have e2 : x' ⟨(y : P), G.le y.2⟩ = extension φ hφ ht y := hx'e y
    have := hΨ x' hx'g z hz
    rw [e2, mulX_apply] at this
    exact this
  by_contra hcon
  push Not at hcon
  set c : ℕ → P := fun n => PowerSeries.coeff n (φ y) with hc
  have hc1 : ∀ n, ‖c n‖ ≤ 1 := fun n => ((hφ y).1.1 n).2.trans hy1
  have hrst : RestrictedSeriesEvaluation.Restricted (φ y) := (hφ y).1.2
  obtain ⟨N, hN⟩ :=
    (hrst.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hmN : m < N := by
    by_contra h
    push Not at h
    have := hN m h
    linarith
  let cO : ℕ → (NormedField.valuation (K := P)).valuationSubring :=
    fun n => ⟨c n, mem_vsub.2 (hc1 n)⟩
  let Fb : Polynomial (residue P) := ∑ n ∈ Finset.range N,
    Polynomial.C (IsLocalRing.residue _ (cO n)) * Polynomial.X ^ n
  have hFm : Fb.coeff m ≠ 0 := by
    simp only [Fb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun n _ hn => if_neg (Ne.symm hn))
      (fun h => absurd (Finset.mem_range.2 hmN) h), if_pos rfl]
    exact residue_ne_zero (le_antisymm (hc1 m) hcon)
  refine uniformContinuous_polynomial_eval U.small.1 Fb hm hFm ((fun z => residuePolynomial (Ψ z)) '' S) (hS.image _) fun τ => ?_
  obtain ⟨tO, rfl⟩ := IsLocalRing.residue_surjective τ
  have ht : ‖(tO : P)‖ ≤ 1 := mem_vsub.1 tO.2
  obtain ⟨z, hzS, hz⟩ := key _ ht
  refine ⟨z, hzS, ?_⟩
  have hF1 : ‖RestrictedSeriesEvaluation.eval (φ y) tO‖ ≤ 1 := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.RestrictedSeriesEvaluation.norm_eval_le ht zero_le_one hc1
  have hΨ1 : ‖Ψ z‖ ≤ 1 := by
    have : Ψ z = RestrictedSeriesEvaluation.eval (φ y) tO - (RestrictedSeriesEvaluation.eval (φ y) tO - Ψ z) := by ring
    rw [this]
    exact (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation.norm_sub _ _).trans (max_le hF1 hz.le)
  have htail : ‖RestrictedSeriesEvaluation.eval (φ y) tO - ∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 / 2 :=
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.norm_tsum_sub_sum_le (summable_eval hrst ht) _ (by norm_num) fun n hn =>
      (norm_term_le ht n).trans (hN n (by simpa using hn)).le
  have hsumO : ((∑ n ∈ Finset.range N, cO n * tO ^ n :
      (NormedField.valuation (K := P)).valuationSubring) : P) =
      ∑ n ∈ Finset.range N, c n * (tO : P) ^ n := by
    push_cast
    rfl
  have hsum1 : ‖∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 := by
    rw [← hsumO]
    exact mem_vsub.1 (Subtype.property _)
  calc residuePolynomial (Ψ z) = residuePolynomial (RestrictedSeriesEvaluation.eval (φ y) tO) := (residuePolynomial_eq_of_lt hF1 hΨ1 hz).symm
    _ = residuePolynomial (∑ n ∈ Finset.range N, c n * (tO : P) ^ n) :=
        residuePolynomial_eq_of_lt hF1 hsum1 (lt_of_le_of_lt htail (by norm_num))
    _ = IsLocalRing.residue _ (∑ n ∈ Finset.range N, cO n * tO ^ n) := by
        rw [← hsumO, residuePolynomial_coe]
    _ = Fb.eval (IsLocalRing.residue _ tO) := by
        simp [Fb, Polynomial.eval_finsetSum, map_sum, map_mul, map_pow]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
