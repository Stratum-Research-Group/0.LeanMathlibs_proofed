import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TeichmullerRescaling
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.coeff_rescaleByTeichmuller {n : ℕ} (ρ : O) (G : MvPowerSeries (Fin n) (WittVector p O)) (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I (rescaleByTeichmuller ρ G) =
      WittVector.teichmuller p ρ ^ I.degree * MvPowerSeries.coeff I G := by
  rw [rescaleByTeichmuller, MvPowerSeries.coeff_rescale]
  congr 1
  unfold Finsupp.prod Finsupp.degree
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.mem_span_teichmuller_of_mul_mem_of_isDistinguished (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {c : O} (hc : c ≠ 0)
    {k : WittVector p O} (hk : ξ * k ∈ Ideal.span {WittVector.teichmuller p c}) :
    k ∈ Ideal.span {WittVector.teichmuller p c} := by
  have := PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hk
  have hyξ : WittVector.teichmuller p c * y ∈ Ideal.span {ξ} :=
    hy ▸ Ideal.mem_span_singleton.mpr ⟨k, rfl⟩
  have h0 := ((hN ξ hξ).2.2.2.2.1 _).mpr hyξ
  rw [(hN ξ hξ).2.1, (hN ξ hξ).1] at h0
  have hv : V.v c ≠ 0 := fun h => hc (V.eq_zero c h)
  have hy0 : untiltNorm V ξ y = 0 := (mul_eq_zero.mp h0).resolve_left hv
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.mp (((hN ξ hξ).2.2.2.2.1 y).mp hy0)
  have e : ξ * (k - WittVector.teichmuller p c * y') = 0 := by rw [mul_sub, hy, hy']; ring
  have hk' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (SchwarzLemmaLinearPart.ne_zero_of_isDistinguished V hξ))
  exact Ideal.mem_span_singleton.mpr ⟨y', hk'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.mem_span_of_rescaleByTeichmuller_mem_span (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {n : ℕ} {ρ : O} (hρ : ρ ≠ 0)
    {Φ f : MvPowerSeries (Fin n) (WittVector p O)} (hξ : IsDistinguished V (MvPowerSeries.coeff 0 Φ))
    (h : rescaleByTeichmuller ρ f ∈ Ideal.span {rescaleByTeichmuller ρ Φ}) : f ∈ Ideal.span {Φ} := by
  have := PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨K, hK⟩ := Ideal.mem_span_singleton.mp h
  have hcoef : ∀ I : Fin n →₀ ℕ, WittVector.teichmuller p ρ ^ I.degree * MvPowerSeries.coeff I f =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I,
        WittVector.teichmuller p ρ ^ q.1.degree * MvPowerSeries.coeff q.1 Φ *
          MvPowerSeries.coeff q.2 K := by
    intro I
    have e := congrArg (MvPowerSeries.coeff I) hK
    rw [coeff_rescaleByTeichmuller, MvPowerSeries.coeff_mul] at e
    rw [e]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_rescaleByTeichmuller]
  have hdiv : ∀ d, ∀ I : Fin n →₀ ℕ, I.degree = d →
      MvPowerSeries.coeff I K ∈ Ideal.span {WittVector.teichmuller p (ρ ^ d)} := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro I hI
    apply mem_span_teichmuller_of_mul_mem_of_isDistinguished V hN hξ (pow_ne_zero d hρ)
    have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal I)
      (fun q => WittVector.teichmuller p ρ ^ q.1.degree * MvPowerSeries.coeff q.1 Φ *
        MvPowerSeries.coeff q.2 K)
      (show ((0 : Fin n →₀ ℕ), I) ∈ Finset.HasAntidiagonal.antidiagonal I from
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add I))
    have hrest : (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal I).erase (0, I),
        WittVector.teichmuller p ρ ^ q.1.degree * MvPowerSeries.coeff q.1 Φ *
          MvPowerSeries.coeff q.2 K) ∈
        Ideal.span {WittVector.teichmuller p (ρ ^ d)} := by
      refine Ideal.sum_mem _ fun q hq => ?_
      obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have h1 : q.1 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, zero_add] at hq'
        exact Prod.ext h0 hq'
      have hdeg : q.1.degree + q.2.degree = d := by rw [← map_add, hq', hI]
      have hpos : q.1.degree ≠ 0 := fun h0 => h1 ((Finsupp.degree_eq_zero_iff _).mp h0)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (ih q.2.degree (by omega) q.2 rfl)
      rw [hy]
      refine Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.coeff q.1 Φ * y, ?_⟩
      rw [← hdeg, map_pow, map_pow, pow_add]
      ring
    have hCoeffMul : MvPowerSeries.coeff 0 Φ * MvPowerSeries.coeff I K =
        WittVector.teichmuller p ρ ^ d * MvPowerSeries.coeff I f -
          ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal I).erase (0, I),
          WittVector.teichmuller p ρ ^ q.1.degree * MvPowerSeries.coeff q.1 Φ *
            MvPowerSeries.coeff q.2 K := by
      rw [← hI, hcoef I, ← hsplit, map_zero, pow_zero, one_mul]
      ring
    rw [hCoeffMul]
    refine Ideal.sub_mem _ (Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.coeff I f, ?_⟩) hrest
    rw [map_pow]
  choose y hy using fun I => Ideal.mem_span_singleton.mp (hdiv _ I rfl)
  let k' : MvPowerSeries (Fin n) (WittVector p O) := fun I => y I
  have hk' : rescaleByTeichmuller ρ k' = K := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_rescaleByTeichmuller, hy I, map_pow]
    rfl
  have hinj : rescaleByTeichmuller ρ f = rescaleByTeichmuller ρ (Φ * k') := by rw [map_mul, hk', hK]
  have hf : f = Φ * k' := by
    refine MvPowerSeries.ext fun I => ?_
    have e := congrArg (MvPowerSeries.coeff I) hinj
    rw [coeff_rescaleByTeichmuller, coeff_rescaleByTeichmuller] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (PowerSeriesReductionMap.teichmuller_ne_zero hρ)) e
  exact Ideal.mem_span_singleton.mpr ⟨k', hf⟩

end TeichmullerRescaling

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormNeZeroOfLocal_of_localRingToCompletionInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hI : LocalRingToCompletionInjective V n S) :
    GaussNormNeZeroOfLocal V n S := by
  intro C j τ₀ J ρ hL hG hρ hρ1 s hs hg0
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨h, hΦ⟩ := GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C j τ₀ J hL hG
  have hπ : V.v (∏ i, τ₀ i ^ C.α i) < 1 := hL.2.2
  suffices hmem : J s ∈ Ideal.span {J (C.definingEquation p)} by
    obtain ⟨t, ht, hts⟩ := hI C j τ₀ J hL hG s hmem
    exact hs t ht hts
  rw [hΦ] at hg0 ⊢
  have hsup := (GaussNormBallPoints.supEqGaussNorm V n _ ρ h (J s) hπ hρ hρ1).1
  rw [hg0] at hsup
  have hc0 : ∀ x : WittVector p O, MvPowerSeries.coeff 0 (distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h) =
      (p : WittVector p O) - WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) *
        MvPowerSeries.coeff 0 h := by
    intro _
    simp [distinguishedPowerSeries, MvPowerSeries.algebraMap_apply]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling.mem_span_of_rescaleByTeichmuller_mem_span V hN hρ ?_ ?_
  · rw [hc0 0]
    exact isDistinguishedSubTeichmuller V _ _ hπ
  · rw [rescaleByTeichmuller_distinguishedPowerSeries]
    refine GaussNormBallPoints.memSpanOfVanishesOnBall V n _ (rescaleByTeichmuller ρ h) (rescaleByTeichmuller ρ (J s)) hπ fun ε ψ hψ => ?_
    have hρpos : 0 < V.v ρ := by
      rw [pos_iff_ne_zero]
      exact fun h0 => hρ (V.eq_zero ρ h0)
    have hlt : ∀ i, V.v (ρ * ε i) < V.v ρ := by
      intro i
      rw [map_mul]
      exact mul_lt_of_lt_one_right hρpos (hψ.1 i)
    have hχ : IsOpenUnitBallPoint V (fun i => ρ * ε i) (ψ.comp (scaleAlgHom ρ)) := by
      refine ⟨fun i => lt_of_lt_of_le (hlt i) (V.le_one ρ), fun i => ?_⟩
      rw [AlgHom.comp_apply, scaleAlgHom_apply, rescaleByTeichmuller_X, map_mul, AlgHom.commutes, hψ.2 i,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul]
    have hrad : ballRadius V (fun i => ρ * ε i) ≤ V.v ρ := by
      rw [ballRadius, Finset.sup_le_iff]
      exact fun i _ => (hlt i).le
    have hle := hsup.1 ⟨((fun i => ρ * ε i), ψ.comp (scaleAlgHom ρ)), ⟨hχ, hrad⟩, rfl⟩
    have h0 := le_antisymm hle (by simp)
    have hd : IsDistinguished V ((ψ.comp (scaleAlgHom ρ)) (distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h)) := by
      rw [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, RingHom.id_apply]
      exact isDistinguishedSubTeichmuller V _ _ hπ
    have hm := ((hN _ hd).2.2.2.2.1 _).mp h0
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, scaleAlgHom_apply, scaleAlgHom_apply, rescaleByTeichmuller_distinguishedPowerSeries] at hm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
