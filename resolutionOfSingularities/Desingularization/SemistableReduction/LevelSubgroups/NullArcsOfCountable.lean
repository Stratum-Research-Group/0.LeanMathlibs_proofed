import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.CountableResidueValues
open scoped NNReal Cardinal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation Desingularization.SemistableReduction.AnalyticFrames.RestrictedSeriesEvaluation

theorem approxSubringNullArcsOfCountable_of_tateDivisionWithBounds {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TateDivisionWithBounds.{u}) : ApproxSubringNullArcsOfCountable k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt G φ hφ hKb hη y hy1 m hm
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  have hGA := approxSubringIsAffinoid_of_tateDivisionWithBounds (k := k) hT K P v η j U hv G
  have hext := hGA.2.2.2.2.2.1
  obtain ⟨cK, hcK1, hcK⟩ := hKb
  obtain ⟨cη, hcη1, hcη⟩ := hη
  obtain ⟨S, hS, hSz⟩ := hCnt
  obtain ⟨Ψ, hΨ⟩ := exists_approx_of_isAffinoidPresentation U.aff (y : P) (G.le y.2) hy1
  have key : ∀ t : P, ‖t‖ ≤ 1 → ∃ z ∈ S, ‖RestrictedSeriesEvaluation.eval (φ y) t - Ψ z‖ < 1 := by
    intro t ht
    have hgood : IsBoundedCloseToInclusion G.ι.fieldRange G.subring (pointAt φ hφ ht) := by
      refine ⟨norm_pointAt_le φ hφ ht, max cK 0, max_lt hcK1 one_pos, fun u hu => ?_⟩
      exact norm_pointAt_sub_le φ hφ ht (le_max_right _ _) u fun n hn =>
        (hcK u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨x', hx'g, hx'e⟩ := hext _ hgood
    have hnear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun g => η g) (fun g => x' ⟨η g, U.hL g⟩) := by
      refine ⟨max cη 0, max_lt hcη1 one_pos, fun g => ?_⟩
      have e1 : x' ⟨η g, U.hL g⟩ = pointAt φ hφ ht ⟨η g, G.hL g⟩ := hx'e ⟨η g, G.hL g⟩
      show ‖x' ⟨η g, U.hL g⟩ - η g‖ ≤ max cη 0 * ‖η g‖
      rw [e1]
      exact norm_pointAt_sub_le φ hφ ht (le_max_right _ _) ⟨η g, G.hL g⟩ fun n hn =>
        (hcη ⟨η g, G.hL g⟩ ⟨g, rfl⟩ n hn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨z, hzS, hz⟩ := hSz x' hx'g hnear
    refine ⟨z, hzS, ?_⟩
    have e2 : x' ⟨(y : P), G.le y.2⟩ = pointAt φ hφ ht y := hx'e y
    have := hΨ x' hx'g z hz
    rw [e2, pointAt_apply] at this
    exact this
  by_contra hcon
  push Not at hcon
  set c : ℕ → P := fun n => PowerSeries.coeff n (φ y) with hc
  have hc1 : ∀ n, ‖c n‖ ≤ 1 := fun n => ((hφ y).1.1 n).2.trans hy1
  have hrst : RestrictedSeriesEvaluation.IsRestricted (φ y) := (hφ y).1.2
  obtain ⟨N, hN⟩ := (hrst.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hmN : m < N := by
    by_contra h; push Not at h; have := hN m h; linarith
  let cO : ℕ → (NormedField.valuation (K := P)).valuationSubring := fun n => ⟨c n, mem_valuationSubring_iff.2 (hc1 n)⟩
  let Fb : Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := ∑ n ∈ Finset.range N,
    Polynomial.C (IsLocalRing.residue _ (cO n)) * Polynomial.X ^ n
  have hFm : Fb.coeff m ≠ 0 := by
    simp only [Fb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun n _ hn => if_neg (Ne.symm hn))
      (fun h => absurd (Finset.mem_range.2 hmN) h), if_pos rfl]
    exact residue_ne_zero_of_norm_eq_one (le_antisymm (hc1 m) hcon)
  refine false_of_forall_eval_mem_countable U.small.1 Fb hm hFm ((fun z => residueOfNormLeOne (Ψ z)) '' S) (hS.image _) fun τ => ?_
  obtain ⟨tO, rfl⟩ := IsLocalRing.residue_surjective τ
  have ht : ‖(tO : P)‖ ≤ 1 := mem_valuationSubring_iff.1 tO.2
  obtain ⟨z, hzS, hz⟩ := key _ ht
  refine ⟨z, hzS, ?_⟩
  have hF1 : ‖RestrictedSeriesEvaluation.eval (φ y) tO‖ ≤ 1 := norm_eval_le ht zero_le_one hc1
  have hΨ1 : ‖Ψ z‖ ≤ 1 := by
    have : Ψ z = RestrictedSeriesEvaluation.eval (φ y) tO - (RestrictedSeriesEvaluation.eval (φ y) tO - Ψ z) := by ring
    rw [this]; exact (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_sub_le_max _ _).trans (max_le hF1 hz.le)
  have htail : ‖RestrictedSeriesEvaluation.eval (φ y) tO - ∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 / 2 :=
    Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.norm_tsum_sub_sum_le (summable_coeff_mul_pow hrst ht) _ (by norm_num) fun n hn =>
      (norm_coeff_mul_pow_le ht n).trans (hN n (by simpa using hn)).le
  have hsumO : ((∑ n ∈ Finset.range N, cO n * tO ^ n :
      (NormedField.valuation (K := P)).valuationSubring) : P) =
      ∑ n ∈ Finset.range N, c n * (tO : P) ^ n := by
    push_cast; rfl
  have hsum1 : ‖∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 := by
    rw [← hsumO]; exact mem_valuationSubring_iff.1 (Subtype.property _)
  calc residueOfNormLeOne (Ψ z) = residueOfNormLeOne (RestrictedSeriesEvaluation.eval (φ y) tO) := (residueOfNormLeOne_eq_of_norm_sub_lt_one hF1 hΨ1 hz).symm
    _ = residueOfNormLeOne (∑ n ∈ Finset.range N, c n * (tO : P) ^ n) :=
        residueOfNormLeOne_eq_of_norm_sub_lt_one hF1 hsum1 (lt_of_le_of_lt htail (by norm_num))
    _ = IsLocalRing.residue _ (∑ n ∈ Finset.range N, cO n * tO ^ n) := by rw [← hsumO, residueOfNormLeOne_coe]
    _ = Fb.eval (IsLocalRing.residue _ tO) := by
        simp [Fb, Polynomial.eval_finsetSum, map_sum, map_mul, map_pow]

end Desingularization.SemistableReduction.AnalyticFrames
