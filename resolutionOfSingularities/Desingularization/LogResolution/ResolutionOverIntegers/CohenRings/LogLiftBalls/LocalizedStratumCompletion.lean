import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ProdOneAddXPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TeichmullerRescaling
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.mem_span_of_teichmuller_pow_mul_mem_span (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1) (hπ0 : π₀ ≠ 0)
    (h G : MvPowerSeries (Fin n) (WittVector p O)) :
    ∀ k : ℕ, C (WittVector.teichmuller p π₀) ^ k * G ∈ Ideal.span {distinguishedPowerSeries π₀ h} →
      G ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  intro k
  induction k with
  | zero => intro hk; simpa using hk
  | succ k ih =>
    intro hk
    apply ih
    refine GaussNormBallPoints.gaussQuotTeichmullerTorsionFree V n π₀ π₀ h _ hπ hπ0 le_rfl ?_
    rw [← c_eq_algebraMap, ← mul_assoc, ← pow_succ']
    exact hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.map_prodOneAddXPow {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {n : ℕ} (a : Fin n → ℕ) :
    MvPowerSeries.map φ (prodOneAddXPow K a) = prodOneAddXPow L a := by
  simp only [prodOneAddXPow, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X]

end TeichmullerRescaling

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.localRingToCompletionInjective_of_stratumMapWellDefinedInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hM : MonomialExpansionModuloDivisor V n S)
    (hS : StratumMapWellDefinedInjective V n S) : LocalRingToCompletionInjective V n S := by
  intro C j τ₀ J hL hG s hs
  by_contra hcon
  have hcon' : ∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * s ∉ Ideal.span {C.definingEquation p} :=
    fun t ht hts => hcon ⟨t, ht, hts⟩
  obtain ⟨t₀, E, f, u, ht₀, hsupp, hdec, hfa⟩ := hM C j τ₀ hL s hcon'
  have := UntiltLocalRing.isLocalRing V
  have := PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  have hEne : E.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, Finset.sum_empty, zero_add] at hdec
    exact hcon' t₀ ht₀ (hdec ▸ Ideal.mem_span_singleton.mpr ⟨u, rfl⟩)
  obtain ⟨h, hΦ⟩ := GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C j τ₀ J hL hG
  have hπ : V.v (∏ i, τ₀ i ^ C.α i) < 1 := hL.2.2
  have hπ0 : (∏ i, τ₀ i ^ C.α i) ≠ 0 := hL.2.1
  choose! W hW using hL.1
  have hsm : ∀ a ∈ E, ∀ i, a i ≠ 0 → i ∈ C.xs := fun a ha i hi =>
    (Finset.mem_filter.mp (hsupp a ha i hi)).1
  have hτne : ∀ i ∈ C.xs, τ₀ i ≠ 0 := by
    intro i hi h0
    apply hπ0
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [h0]
    exact zero_pow (Nat.one_le_iff_ne_zero.mp (C.α_pos i hi))
  have hJt : ∀ i ∈ C.xs, J (C.coord i) =
      MvPowerSeries.C (WittVector.teichmuller p (τ₀ i) * W i) * (1 + X i) := by
    intro i hi
    rw [hG.2 i, StrictLogChart.logFactor, if_pos hi, (hW i hi).2, ← c_eq_algebraMap]
    ring
  have hJx : ∀ a ∈ E, J (∏ i, C.coord i ^ a i) =
      MvPowerSeries.C (WittVector.teichmuller p (∏ i, τ₀ i ^ a i)) *
        MvPowerSeries.C (∏ i, W i ^ a i) * prodOneAddXPow (WittVector p O) a := by
    intro a ha
    have e : ∀ i, J (C.coord i) ^ a i =
        MvPowerSeries.C (WittVector.teichmuller p (τ₀ i ^ a i)) * MvPowerSeries.C (W i ^ a i) *
          (1 + X i) ^ a i := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      · rw [hJt i (hsm a ha i hai), mul_pow, map_mul, mul_pow, map_pow, map_pow, map_pow]
    rw [map_prod]
    simp_rw [map_pow]
    rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_mul_distrib, Finset.prod_mul_distrib, prodOneAddXPow,
      ← map_prod, ← map_prod, ← map_prod]
  obtain ⟨a1, ha1, hmax⟩ := Finset.exists_max_image E (fun a => V.v (∏ i, τ₀ i ^ a i)) hEne
  have hσ : (∏ i, τ₀ i ^ a1 i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hai : a1 i = 0
    · rw [hai, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hτne i (hsm a1 ha1 i hai))
  have hc : ∀ a ∈ E, ∃ c, ∏ i, τ₀ i ^ a i = (∏ i, τ₀ i ^ a1 i) * c := fun a ha =>
    V.dvd_of_le _ _ (hmax a ha)
  choose! c hc using hc
  set σ := ∏ i, τ₀ i ^ a1 i with hσdef
  set G := ∑ a ∈ E, MvPowerSeries.C (WittVector.teichmuller p (c a)) *
      MvPowerSeries.C (∏ i, W i ^ a i) * prodOneAddXPow (WittVector p O) a * J (f a)
    with hGdef
  have hJ0 : J (t₀ * s) = MvPowerSeries.C (WittVector.teichmuller p σ) * G + J (C.definingEquation p) * J u := by
    rw [hdec, map_add, map_sum, map_mul, hGdef, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, hJx a ha, hc a ha, map_mul, map_mul]
    ring
  have hGm : MvPowerSeries.C (WittVector.teichmuller p σ) * G ∈
      Ideal.span {distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h} := by
    rw [← hΦ]
    have e : MvPowerSeries.C (WittVector.teichmuller p σ) * G =
        J t₀ * J s - J (C.definingEquation p) * J u := by
      rw [← map_mul, hJ0]
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hs)
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hσpos : 0 < V.v σ := by
    rw [pos_iff_ne_zero]
    exact fun h0 => hσ (V.eq_zero _ h0)
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hσpos hπ
  obtain ⟨d, hd⟩ := V.dvd_of_le ((∏ i, τ₀ i ^ C.α i) ^ k) σ (by rw [map_pow]; exact hk.le)
  have hGΦ : G ∈ Ideal.span {distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h} := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.mem_span_of_teichmuller_pow_mul_mem_span V hπ hπ0 h G k ?_
    rw [← map_pow, ← map_pow, hd, map_mul, map_mul,
      mul_comm (MvPowerSeries.C (WittVector.teichmuller p σ)), mul_assoc]
    exact Ideal.mul_mem_left _ _ hGm
  set φ : WittVector p O →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp WittVector.constantCoeff with hφ
  have hres : ∀ x : WittVector p O, φ x = 0 ↔ V.v (WittVector.constantCoeff x) < 1 := by
    intro x
    rw [hφ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      UntiltLocalRing.mem_nonunits_iff_v_lt_one]
  have hredΦ : MvPowerSeries.map φ (distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h) = 0 := by
    rw [distinguishedPowerSeries, ← c_eq_algebraMap, map_sub, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C,
      (hres _).mpr (by rw [PowerSeriesReductionMap.constantCoeff_p_eq_zero, map_zero]; exact zero_lt_one),
      (hres _).mpr (by rw [PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hπ)]
    simp
  have hredG : MvPowerSeries.map φ G = 0 := by
    obtain ⟨K, hK⟩ := Ideal.mem_span_singleton.mp hGΦ
    rw [hK, map_mul, hredΦ, zero_mul]
  set F : (Fin n → ℕ) → MvPowerSeries (Fin n) (IsLocalRing.ResidueField O) := fun a =>
    MvPowerSeries.C (φ (WittVector.teichmuller p (c a))) * MvPowerSeries.C (φ (∏ i, W i ^ a i)) *
      MvPowerSeries.map φ (J (f a))
    with hFdef
  have hsum : ∑ a ∈ E, prodOneAddXPow _ a * F a = 0 := by
    rw [← hredG, hGdef, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.map_prodOneAddXPow, MvPowerSeries.map_C, MvPowerSeries.map_C, hFdef]
    ring
  have hFT : ∀ a ∈ E, ∀ I : Fin n →₀ ℕ, (∃ i ∈ vanishingLogCoordinates V C τ₀, I i ≠ 0) → coeff I (F a) = 0 := by
    intro a _ I hI
    rw [hFdef]
    simp only [mul_assoc, coeff_C_mul, coeff_map]
    rw [(hres _).mpr ((hS C j τ₀ J hL hG (f a)).1 I hI), mul_zero, mul_zero]
  have hF1 := eq_zero_of_sum_prodOneAddXPow_mul_eq_zero (vanishingLogCoordinates V C τ₀) F E hsupp hFT hsum a1 ha1
  obtain ⟨I, hI⟩ := (hS C j τ₀ J hL hG (f a1)).2 (hfa a1 ha1)
  have e := congrArg (coeff I) hF1
  rw [hFdef] at e
  simp only [mul_assoc, coeff_C_mul, coeff_map, map_zero] at e
  have hc1 : c a1 = 1 := by
    refine mul_left_cancel₀ hσ ?_
    rw [mul_one]
    exact (hc a1 ha1).symm
  have hWu : IsUnit (∏ i, W i ^ a1 i) := by
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => ?_
    by_cases hai : a1 i = 0
    · rw [hai, pow_zero]
      exact isUnit_one
    · exact (hW i (hsm a1 ha1 i hai)).1.pow _
  have h1 : φ (WittVector.teichmuller p (c a1)) ≠ 0 := by
    rw [hc1, map_one, map_one]
    exact one_ne_zero
  have h2 : φ (∏ i, W i ^ a1 i) ≠ 0 := (hWu.map φ).ne_zero
  rcases mul_eq_zero.mp e with e1 | e2
  · exact h1 e1
  · rcases mul_eq_zero.mp e2 with e3 | e4
    · exact h2 e3
    · exact hI ((hres _).mp e4)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
