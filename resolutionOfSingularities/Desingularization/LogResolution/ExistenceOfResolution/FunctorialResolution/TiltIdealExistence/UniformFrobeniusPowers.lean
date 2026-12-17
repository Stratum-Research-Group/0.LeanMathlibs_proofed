import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftPerfectRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.UntiltNormPowerEqTiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.WittVectorTeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.UniformFrobeniusPowers
section

open WittVector NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_uniform_distinguished_approximation (Bb : Type u) [CommRing Bb] [CharP Bb p] [PerfectRing Bb p] (f : Bb)
    (G z : WittVector p Bb) (m : ℕ) :
    ∃ c : Bb, ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : Bb →+* O),
      V.v (τ f) < 1 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G))
          (WittVector.map τ z - WittVector.teichmuller p (τ c)) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G)) (p : WittVector p O) *
          max (V.v (τ c)) (V.v (τ f) ^ m) := by
  let S := _root_.Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.wittTeichmullerDecomposition p (R := Bb)
  refine ⟨S.red (S.approximationSeq f (-G) z m), ?_⟩
  intro O _ _ _ V τ hτ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.isDomain_of_perfectCompleteValuation V
  set c := S.red (S.approximationSeq f (-G) z m) with hc
  set zm := S.approximationSeq f (-G) z m with hzm
  have hξ : WittVector.map τ ((p : WittVector p Bb) - teichmuller p f * G)
      = (p : WittVector p O) - teichmuller p (τ f) * WittVector.map τ G := by
    rw [map_sub, map_mul, map_natCast, map_teichmuller]
  refine ⟨by rw [hξ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V _ _ hτ, ?_⟩
  set ξ := WittVector.map τ ((p : WittVector p Bb) - teichmuller p f * G) with hξdef
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.sub_approximationSeq_mem_span S f G z m)
  have hdec := S.decomp zm
  have hFF : S.p - S.teich f * G = (p : WittVector p Bb) - teichmuller p f * G := rfl
  have hS : S.teich (S.red zm) = teichmuller p c := rfl
  have hSp : S.p = (p : WittVector p Bb) := rfl
  have hzc : z - teichmuller p c = ((p : WittVector p Bb) - teichmuller p f * G) * s
      + (p : WittVector p Bb) * S.d zm := by
    rw [← hFF, ← hS, ← hSp]; linear_combination hs.symm + hdec
  have himg : WittVector.map τ z - teichmuller p (τ c) =
      (p : WittVector p O) * WittVector.map τ (S.d zm) + ξ * WittVector.map τ s := by
    have := congrArg (WittVector.map τ) hzc
    rw [map_sub, map_teichmuller, map_add, map_mul, map_mul, map_natCast] at this
    rw [this, hξdef]; ring
  rw [himg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.untiltNorm_add_mul]
  let N := _root_.Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.comapWittVectorNorms p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) τ
  have hb := N.norm_approximationSeq_le_max f (-G) z (V.v (τ f) : ℝ) (V.v (τ f)).2 (by exact_mod_cast hτ) le_rfl
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.wittDigitNorm_le_one _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.wittDigitNorm_le_one _) m
  have hd : N.nA (S.d zm) ≤ N.nA zm := N.nA_d zm
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_max, NNReal.coe_pow]
  calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((p : WittVector p O) * WittVector.map τ (S.d zm)) : ℝ)
      ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.wittDigitNorm p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) (WittVector.map τ (S.d zm)) :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.untiltNorm_p_mul_le_mul_wittDigitNorm V ξ _
    _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) * max (V.v (τ c) : ℝ) ((V.v (τ f) : ℝ) ^ m) := by
      apply mul_le_mul_of_nonneg_left _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)).2
      rw [max_comm]
      exact hd.trans hb

end

section

open NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_frobenius_power_uniform (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h : S) (m : ℕ) :
    ∃ (s : ℕ) (c : S), ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
      (τ : S →+* O) (jτ : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
      (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ m)) ^ (p ^ s) =
        max (V.v (τ c)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ (m * p ^ s)) := by
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift_of_perfectRing.{u, u} p n S
  by_cases hpS : (p : S) ∈ nonunits S
  swap
  · refine ⟨0, 0, fun O _ _ _ V τ _ _ _ => ?_⟩
    exfalso
    have : Nontrivial O := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
    have hu : IsUnit (p : S) := by
      by_contra hh; exact hpS hh
    have := hu.map τ
    rw [map_natCast, CharP.cast_eq_zero] at this
    exact not_isUnit_zero this
  have : CharP (S ⧸ Ideal.span {(p : S)}) p := CharP.quotient S p hpS
  let Q := S ⧸ Ideal.span {(p : S)}
  let R := PerfectClosure Q p
  let π : S →+* R := (PerfectClosure.of Q p).comp (Ideal.Quotient.mk _)
  obtain ⟨j0, hj0, -⟩ := hT R C π
  let xa : S := ∏ i, C.coord i ^ C.α i
  obtain ⟨c0, hc0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_uniform_distinguished_approximation R (π xa) (j0 C.g) (j0 h) m
  obtain ⟨k, y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.exists_pow_eq_perfectClosure_of p c0
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨k, c, fun O _ _ _ V τ jτ hτ hjτ => ?_⟩
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hτp : ∀ a ∈ Ideal.span {(p : S)}, τ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  let τq : Q →+* O := Ideal.Quotient.lift _ τ hτp
  let τt : R →+* O := PerfectClosure.lift Q p O τq
  have hτt : ∀ s, τt (π s) = τ s := fun s => by
    have e := RingHom.congr_fun ((PerfectClosure.lift Q p O).symm_apply_apply τq)
      (Ideal.Quotient.mk _ s)
    exact e
  have hW : (WittVector.map τt).comp j0 = jτ := by
    obtain ⟨j, -, hu⟩ := hT O C τ
    have e1 := hu jτ hjτ
    have e2 := hu ((WittVector.map τt).comp j0) ⟨?_, ?_⟩
    · rw [e1, e2]
    · ext s
      have := RingHom.congr_fun hj0.1 s
      simp only [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.map_coeff] at this ⊢
      rw [this, hτt]
    · intro i
      simp only [RingHom.comp_apply, hj0.2 i, WittVector.map_teichmuller, hτt]
  have hxa : j0 xa = WittVector.teichmuller p (π xa) := by
    simp only [xa, map_prod, map_pow, hj0.2]
  have hf : τt (π xa) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ := by
    rw [hτt]; simp only [xa, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hFF : jτ (C.equation p) = WittVector.map τt ((p : WittVector p R) -
      WittVector.teichmuller p (π xa) * j0 C.g) := by
    rw [← hW, RingHom.comp_apply, ← hxa]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, xa]
  have hh : jτ h = WittVector.map τt (j0 h) := by rw [← hW]; rfl
  have hlt : V.v (τt (π xa)) < 1 := hf ▸ hτ.2
  obtain ⟨hD, hB⟩ := hc0 O V τt hlt
  rw [← hFF] at hD hB
  rw [← hh, hf] at hB
  have hc : τ c = τt c0 ^ p ^ k := by
    rw [← hτt, ← map_pow, ← hy]; rfl
  have hξ : jτ (C.equation p) = (p : WittVector p O) -
      WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * jτ C.g := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, map_prod, map_pow, hjτ.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]
  have hpmem : (p : WittVector p O) ∈ Ideal.span
      ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ), jτ (C.equation p)} : Set (WittVector p O)) := by
    have e : (p : WittVector p O) = jτ C.g * WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) +
        1 * jτ (C.equation p) := by rw [hξ]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hε : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (p : WittVector p O) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) :=
    csInf_le (OrderBot.bddBelow _) ⟨_, hpmem, rfl⟩
  have hNξ := hN _ hD
  have hTm := hNξ.1 (τt c0)
  have hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p))
      (jτ h - WittVector.teichmuller p (τt c0))) (V.v (τt c0)) := by
    have := hNξ.2.2.1 (jτ h - WittVector.teichmuller p (τt c0)) (WittVector.teichmuller p (τt c0))
    rwa [sub_add_cancel, hTm] at this
  have ha : V.v (τt c0) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p))
      (jτ h - WittVector.teichmuller p (τt c0))) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_sub_le_max V hN hD (jτ h) (jτ h - WittVector.teichmuller p (τt c0))
    rwa [sub_sub_cancel, hTm] at this
  have hk := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.max_eq_max_of_le hH ha hB (hε.trans_lt hτ.2)
  rw [hk, hc, map_pow, pow_mul]
  exact (pow_left_mono _).map_max

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.UniformFrobeniusPowers
