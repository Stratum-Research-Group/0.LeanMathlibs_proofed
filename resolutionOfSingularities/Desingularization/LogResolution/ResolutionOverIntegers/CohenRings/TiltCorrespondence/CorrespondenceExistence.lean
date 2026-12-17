import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RingHomExtModNilpotent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence


open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace EveryPointCorrespondsToTilt
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.mem_span_teichmuller_natCast_of_constantCoeff_mem (ϖ : O) (x : WittVector p O)
    (hx : WittVector.constantCoeff x ∈ Ideal.span {ϖ}) :
    x ∈ Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
  have h0 : WittVector.constantCoeff
      (x - WittVector.teichmuller p ϖ * WittVector.teichmuller p c) = 0 := by
    rw [map_sub, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_teichmuller, ← hc, mul_comm, sub_self]
  obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero _ h0
  have : x = WittVector.teichmuller p c * WittVector.teichmuller p ϖ
      + y * (p : WittVector p O) := by linear_combination hy
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.constantCoeff_mem_span_of_mem_span_teichmuller_natCast (ϖ : O) (x : WittVector p O)
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} :
      Set (WittVector p O))) :
    WittVector.constantCoeff x ∈ Ideal.span {ϖ} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  rw [map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ϖ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.span_teichmuller_pair_eq_of_sub_mem (ϖ : O) (ξ : WittVector p O)
    (h : ξ - (p : WittVector p O) ∈ Ideal.span {WittVector.teichmuller p ϖ}) :
    Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} :
        Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have hl : ∀ y : WittVector p O, WittVector.teichmuller p ϖ ∈
      Ideal.span ({WittVector.teichmuller p ϖ, y} : Set (WittVector p O)) := fun y =>
    Ideal.subset_span (Set.mem_insert _ _)
  have hr : ∀ y : WittVector p O,
      y ∈ Ideal.span ({WittVector.teichmuller p ϖ, y} : Set (WittVector p O)) := fun y =>
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hl _, ?_⟩
    have : ξ = c * WittVector.teichmuller p ϖ + (p : WittVector p O) := by
      linear_combination -hc
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hl _)) (hr _)
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hl _, ?_⟩
    have : (p : WittVector p O) = ξ - c * WittVector.teichmuller p ϖ := by
      linear_combination hc
    rw [SetLike.mem_coe, this]
    exact Ideal.sub_mem _ (hr _) (Ideal.mul_mem_left _ _ (hl _))

end EveryPointCorrespondsToTilt

namespace EveryPointCorrespondsToTilt
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.sub_mem_span_distinguished_of_coord_sub_mem (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ} {S : Type w} [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (f g : S →+* WittVector p O)
    (ht : ∀ i, f (C.coord i) - g (C.coord i) ∈ Ideal.span {ξ})
    (a : O) (hva : V.v a < 1)
    (hs : ∀ s, f s - g s ∈
      Ideal.span ({WittVector.teichmuller p a, ξ} : Set (WittVector p O))) :
    ∀ s, f s - g s ∈ Ideal.span {ξ} := by
  classical
  obtain ⟨-, hmul, -, hle, hzero, -, -, -, -, hunit, hp1⟩ := hN ξ hξ
  by_cases ha : a = 0
  · intro s
    simpa [ha, Ideal.span_insert_zero] using hs s
  have hv0 : 0 < V.v a := pos_iff_ne_zero.2 (fun h => ha (V.eq_zero _ h))
  obtain ⟨M, hM⟩ := _root_.exists_pow_lt_of_lt_one hv0 hp1
  have hpow : ∀ M : ℕ, untiltNorm V ξ ((p : WittVector p O) ^ M) =
      untiltNorm V ξ (p : WittVector p O) ^ M := by
    intro M
    induction M with
    | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
    | succ M ih => rw [pow_succ, hmul, ih, pow_succ]
  have hpM : (p : WittVector p O) ^ M ∈
      Ideal.span ({WittVector.teichmuller p a, ξ} : Set (WittVector p O)) :=
    (hle _ _).1 (by rw [hpow]; exact hM.le)
  have hk : ∀ (k : ℕ) (s : S), f s - g s ∈
      Ideal.span ({WittVector.teichmuller p (a ^ k), ξ} : Set (WittVector p O)) := by
    intro k
    set J := Ideal.span ({WittVector.teichmuller p (a ^ k), ξ} : Set (WittVector p O))
      with hJ
    have hξ0 : Ideal.Quotient.mk J ξ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    have toq : ∀ x : WittVector p O,
        x ∈ Ideal.span ({WittVector.teichmuller p a, ξ} : Set (WittVector p O)) →
        Ideal.Quotient.mk J x ∈
          Ideal.span {Ideal.Quotient.mk J (WittVector.teichmuller p a)} := by
      intro x hx
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hx
      refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk J c, ?_⟩
      rw [← hcd, map_add, map_mul, map_mul, hξ0, mul_zero, add_zero]
    have haN : (Ideal.Quotient.mk J (WittVector.teichmuller p a)) ^ k = 0 := by
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    have heq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.ringHom_ext_mod_nilpotent C
      (Ideal.Quotient.mk J (WittVector.teichmuller p a)) k haN
      ⟨M, by rw [← map_natCast (Ideal.Quotient.mk J), ← map_pow]; exact toq _ hpM⟩
      ((Ideal.Quotient.mk J).comp f) ((Ideal.Quotient.mk J).comp g)
      (fun i => Ideal.Quotient.eq.2 (Ideal.span_mono (Set.subset_insert _ _) (ht i)))
      (fun s => by simp only [RingHom.comp_apply]; rw [← map_sub]; exact toq _ (hs s))
    intro s
    exact Ideal.Quotient.eq.1 (RingHom.congr_fun heq s)
  intro s
  rw [← hzero]
  by_contra hne
  obtain ⟨k, hk'⟩ := _root_.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hva
  have := (hle _ _).2 (hk k s)
  rw [map_pow] at this
  exact absurd hk' (not_lt.2 this)

end EveryPointCorrespondsToTilt

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.everyPointCorrespondsToTilt_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]
    (hN : UntiltNormIsValuation V) (hU : IsUnitOfDistinguishedDvd V) (hTeichmullerChartLift : TeichmullerLiftIsChartLift V n S) : EveryPointCorrespondsToTilt V n S := by
  classical
  intro _hAC C j τ₀ σ hL hξ hσ
  set ξ := j (C.definingEquation p) with hξdef
  obtain ⟨hT, hmul, -, hle, hzero, -, hcongr, -, -, hunit, -⟩ := hN ξ hξ
  obtain ⟨hw, hπ0, hπ1⟩ := hL
  have hvs : ∀ i ∈ C.xs, V.v (σ i) = V.v (τ₀ i) := by
    intro i hi
    obtain ⟨w, hwu, hjw⟩ := hw i hi
    have h1 := hcongr _ _ (hσ i)
    rw [hjw, hmul, hT, hT, hunit w hwu, mul_one] at h1
    exact h1.symm
  set ϖ : O := ∏ i, σ i ^ C.α i with hϖ
  set π₀ : O := ∏ i, τ₀ i ^ C.α i with hπ₀
  have hvv : V.v ϖ = V.v π₀ := by
    rw [hϖ, hπ₀, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · rw [map_pow, map_pow, hvs i hi]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    apply hπ0
    apply V.eq_zero
    rw [← hvv, h0, map_zero]
  have hϖ1 : V.v ϖ < 1 := hvv ▸ hπ1
  have hdiv : ϖ ∣ π₀ := V.dvd_of_le _ _ hvv.ge
  have hjx : WittVector.teichmuller p ϖ ∣ j (∏ i, C.coord i ^ C.α i) := by
    have h1 : WittVector.teichmuller p π₀ ∣ j (∏ i, C.coord i ^ C.α i) := by
      rw [map_prod, map_prod]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      rw [map_pow, map_pow]
      by_cases hi : i ∈ C.xs
      · obtain ⟨w, -, hjw⟩ := hw i hi
        rw [hjw]; exact pow_dvd_pow_of_dvd (Dvd.intro _ rfl) _
      · rw [C.α_zero i hi, pow_zero, pow_zero]
    exact (map_dvd (WittVector.teichmuller p) hdiv).trans h1
  have hξp : ξ - (p : WittVector p O) ∈ Ideal.span {WittVector.teichmuller p ϖ} := by
    rw [hξdef, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast,
      sub_sub_cancel_left]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 hjx))
  have hKeq := span_teichmuller_pair_eq_of_sub_mem ϖ ξ hξp
  have hmemK : ∀ x : WittVector p O, WittVector.constantCoeff x ∈ Ideal.span {ϖ} →
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) :=
    fun x hx => hKeq ▸ mem_span_teichmuller_natCast_of_constantCoeff_mem ϖ x hx
  have hccK : ∀ x : WittVector p O,
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) →
      WittVector.constantCoeff x ∈ Ideal.span {ϖ} :=
    fun x hx => constantCoeff_mem_span_of_mem_span_teichmuller_natCast ϖ x (hKeq ▸ hx)
  have hcomplete : IsAdicComplete (Ideal.span {ϖ}) O := V.complete ϖ hϖ0 hϖ1
  let mkϖ : O →+* O ⧸ Ideal.span {ϖ} := Ideal.Quotient.mk _
  have hbij := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p (Fact.out : p.Prime) S n (fun i => C.coord i) C.fpair O
    (Ideal.span {ϖ}) (Submodule.fg_span_singleton _) hcomplete
    ⟨1, by rw [pow_one, CharP.cast_eq_zero]; exact Ideal.zero_mem _⟩ (Ideal.span {ϖ}) le_rfl
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.isAdicClosed_self _)
  obtain ⟨g, hg⟩ := hbij.2 ⟨(mkϖ.comp (WittVector.constantCoeff.comp j), σ), fun i => by
    show mkϖ (σ i) = mkϖ (WittVector.constantCoeff (j (C.coord i)))
    refine (Ideal.Quotient.eq.2 ?_).symm
    have := hccK _ (Ideal.span_mono (Set.subset_insert _ _) (hσ i))
    rwa [map_sub, PowerSeriesReductionMap.constantCoeff_teichmuller] at this⟩
  let τ : S →+* O := g
  have hτt : ∀ i, τ (C.coord i) = σ i := fun i => congrFun (congrArg (fun q => q.1.2) hg) i
  have hτmod : ∀ s, WittVector.constantCoeff (j s) - τ s ∈ Ideal.span {ϖ} := by
    intro s
    have h := RingHom.congr_fun (congrArg (fun q => q.1.1) hg) s
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.toReductionWithLiftedGenerators, RingHom.comp_apply] at h
    exact Ideal.Quotient.eq.1 h.symm
  have hxal : boundaryMonomialAt C τ = ϖ := by
    unfold boundaryMonomialAt
    exact Finset.prod_congr rfl fun i _ => by rw [hτt]
  have htilt : IsTiltPoint V C τ := by
    unfold IsTiltPoint; rw [hxal]; exact ⟨hϖ0, hϖ1⟩
  have hjs : ∀ s, j s - WittVector.teichmuller p (τ s) ∈
      Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := fun s =>
    hmemK _ (by rw [map_sub, PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hτmod s)
  refine ⟨τ, hτt, ⟨htilt, ?_, ?_⟩, ?_⟩
  · intro i _
    rw [hτt, (hzero _).2 (hσ i)]
    exact zero_le
  · intro s; rw [hxal]; exact hjs s
  · intro jτ hjτ
    obtain ⟨hcc, hjt⟩ := hjτ
    have hdiff : ∀ s, j s - jτ s ∈ Ideal.span {ξ} := by
      refine sub_mem_span_distinguished_of_coord_sub_mem V hN hξ C j jτ (fun i => ?_) ϖ hϖ1 (fun s => ?_)
      · rw [hjt, hτt]; exact hσ i
      · refine hmemK _ ?_
        have h := RingHom.congr_fun hcc s
        simp only [RingHom.comp_apply] at h
        rw [map_sub, h]
        exact hτmod s
    refine ⟨?_, hdiff⟩
    have hin : jτ (C.definingEquation p) ∈ Ideal.span {ξ} := by
      have h2 : jτ (C.definingEquation p) = ξ - (j (C.definingEquation p) - jτ (C.definingEquation p)) := by rw [hξdef]; ring
      rw [h2]
      exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self ξ) (hdiff _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hin
    have hd' := (hTeichmullerChartLift C τ jτ htilt ⟨hcc, hjt⟩).2
    have hcu := hU ξ (jτ (C.definingEquation p)) c hξ hd' (by rw [← hc, mul_comm])
    rw [← hc, mul_comm]
    exact Ideal.span_singleton_mul_right_unit hcu ξ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
