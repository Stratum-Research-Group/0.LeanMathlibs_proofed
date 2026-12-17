import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.MultiplicationMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnitCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonicRootsInUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.SmallRoots
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.det_multiplicationMatrix_sub_mem (π₀ : O) (P r r1 : Polynomial (WittVector p O)) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n)
    (hr : r = Polynomial.C (p : WittVector p O) - Polynomial.C (WittVector.teichmuller p π₀) * r1) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P r n).det - (p : WittVector p O) ^ n * 1 ∈
      Ideal.span {WittVector.teichmuller p π₀} := by
  set f := Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p π₀})
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial
      (WittVector p O ⧸ Ideal.span {WittVector.teichmuller p π₀}) with hs | hs
  · exact Subsingleton.elim _ _
  have hf0 : f (WittVector.teichmuller p π₀) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hrm : r.map f = Polynomial.C (f p) := by
    rw [hr, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hf0,
      Polynomial.C_0, zero_mul, sub_zero]
  rw [map_sub, RingHom.map_det, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix_map f P r hP n, hrm,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.det_multiplicationMatrix_C _ (hP.map f) n (by rw [hP.natDegree_map f, hn]), map_mul, map_pow, map_one,
    mul_one, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_small_root (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (ϖ : O)
    (hϖ0 : 0 < V.v ϖ)
    (hϖ : V.v ϖ < 1) (P : Polynomial (WittVector p O)) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n) (hn1 : 0 < n)
    (hlow : ∀ i < n, P.coeff i ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)))
    (τ : O)
    (hroot : P.eval (WittVector.teichmuller p τ) ∈ Ideal.span {ξ}) : V.v τ < 1 := by
  obtain ⟨htm, -, -, hle, -, -, -, -, -, -, hp1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  set m := max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)) (V.v ϖ) with hm
  have hm1 : m < 1 := max_lt hp1 hϖ
  obtain ⟨c, hc⟩ := V.exists_val m (lt_of_lt_of_le hϖ0 (le_max_right _ _)) hm1.le
  set J := Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) with hJ
  have hpJ : (p : WittVector p O) ∈ J := (hle _ c).1 (by rw [hc]; exact le_max_left _ _)
  have hϖJ : WittVector.teichmuller p ϖ ∈ J :=
    (hle _ c).1 (by rw [hc, htm]; exact le_max_right _ _)
  have hξJ : Ideal.span {ξ} ≤ J :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hcn : P.coeff n = 1 := by rw [← hn]; exact hP.coeff_natDegree
  have hsum : P.eval (WittVector.teichmuller p τ) =
      ∑ i ∈ Finset.range n, P.coeff i * WittVector.teichmuller p τ ^ i +
        WittVector.teichmuller p τ ^ n := by
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hcn, one_mul]
  have hτn : WittVector.teichmuller p τ ^ n ∈ J := by
    have h1 : ∑ i ∈ Finset.range n, P.coeff i * WittVector.teichmuller p τ ^ i ∈ J :=
      J.sum_mem fun i hi =>
        J.mul_mem_right _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.span_p_teichmuller_le J ϖ hpJ hϖJ (hlow i (Finset.mem_range.1 hi)))
    have h2 := J.sub_mem (hξJ hroot) h1
    rwa [hsum, add_sub_cancel_left] at h2
  have h3 := (hle _ c).2 hτn
  rw [← map_pow, htm, map_pow, hc] at h3
  by_contra h4
  rw [not_lt] at h4
  have h5 : 1 ≤ V.v τ ^ n := one_le_pow₀ h4
  exact absurd (lt_of_le_of_lt (h5.trans h3) hm1) (lt_irrefl _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_distinguished_root (hPD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (π₀ : O)
    (hπ : V.v π₀ < 1) (P r r1 : Polynomial (WittVector p O)) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n)
    (hn1 : 0 < n)
    (hr : r = Polynomial.C (p : WittVector p O) - Polynomial.C (WittVector.teichmuller p π₀) * r1) :
    ∃ (ξ : WittVector p O) (τ : O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ ∧
      P.eval (WittVector.teichmuller p τ) ∈ Ideal.span {ξ} ∧
      r.eval (WittVector.teichmuller p τ) ∈ Ideal.span {ξ} := by
  obtain ⟨ξ, hξ, hdvd⟩ :=
    hPD p O V hAC _ 1 π₀ n hn1 hπ isUnit_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.det_multiplicationMatrix_sub_mem π₀ P r r1 hP n hn hr)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ
  set f := Ideal.Quotient.mk (Ideal.span {ξ}) with hf
  have hdet : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix (P.map f) (r.map f) n).det = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix_map f P r hP n, ← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hdvd)
  obtain ⟨y, hy1, hy2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_common_root_of_det_eq_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingMonicHasRoot_of_quotSpanEquivUntiltQuot V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.quotSpanEquivUntiltQuot V) hAC ξ hξ) (P.map f) (r.map f)
    (hP.map f) n (by rw [hP.natDegree_map f, hn]) hdet
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨τ, hτ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC ξ hξ b
  have hb : f b = f (WittVector.teichmuller p τ) := Ideal.Quotient.eq.2 hτ
  refine ⟨ξ, τ, hξ, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hf, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
      ← hb]
    exact hy1
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hf, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
      ← hb]
    exact hy2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.SmallRoots
