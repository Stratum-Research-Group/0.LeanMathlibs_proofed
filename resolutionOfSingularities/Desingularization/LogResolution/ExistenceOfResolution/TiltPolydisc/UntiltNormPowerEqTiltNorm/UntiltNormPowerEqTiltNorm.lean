import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.UntiltNormPowerEqTiltNorm
section
open NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.max_eq_max_of_le {H a D ε M : ℝ≥0} (hH : H ≤ max D a) (ha : a ≤ max H D) (hD : D ≤ ε * max a M)
    (hε : ε < 1) : max H M = max a M := by
  have hDX : D ≤ max a M := hD.trans (mul_le_of_le_one_left zero_le hε.le)
  apply le_antisymm
  · exact max_le ((hH.trans (max_le hDX (le_max_left _ _)))) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    by_contra hlt
    push Not at hlt
    have hX : max a M = a := max_eq_left ((le_max_right _ _).trans hlt.le)
    have ha0 : 0 < a := lt_of_le_of_lt zero_le hlt
    have hDa : D < a := by
      rw [hX] at hD
      exact lt_of_le_of_lt hD (mul_lt_of_lt_one_left ha0 hε)
    have hHa : H < a := lt_of_le_of_lt (le_max_left _ _) hlt
    exact absurd ha (not_le.2 (max_lt hHa hDa))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.exists_pow_eq_perfectClosure_of {K : Type u} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (b : PerfectClosure K p) : ∃ (k : ℕ) (y : K), PerfectClosure.of K p y = b ^ p ^ k := by
  induction b using PerfectClosure.induction_on with
  | _ x =>
    obtain ⟨k, y⟩ := x
    refine ⟨k, y, ?_⟩
    rw [← PerfectClosure.iterate_frobenius_mk K p k y, iterate_frobenius]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNorm_pow_eq_tiltNorm {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type u) [CommRing S]
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLiftOfPerfectRing.{u, u} p n S) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm V n S := by
  intro C h m
  by_cases hne : Nonempty (S →+* O)
  swap
  · exact ⟨0, 0, fun τ _ _ _ => absurd ⟨τ⟩ hne⟩
  obtain ⟨τ0⟩ := hne
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  have hpS : (p : S) ∈ nonunits S := fun hu => by
    have := hu.map τ0
    rw [map_natCast, CharP.cast_eq_zero] at this
    exact not_isUnit_zero this
  have : CharP (S ⧸ Ideal.span {(p : S)}) p := CharP.quotient S p hpS
  let Q := S ⧸ Ideal.span {(p : S)}
  let R := PerfectClosure Q p
  let π : S →+* R := (PerfectClosure.of Q p).comp (Ideal.Quotient.mk _)
  obtain ⟨j0, hj0, -⟩ := hT R C π
  let xa : S := ∏ i, C.coord i ^ C.α i
  obtain ⟨c0, hc0⟩ := hA R (π xa) (j0 C.g) (j0 h) m
  obtain ⟨k, y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.exists_pow_eq_perfectClosure_of p c0
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨k, c, fun τ jτ hτ hjτ => ?_⟩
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
  obtain ⟨hD, hB⟩ := hc0 τt hlt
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
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.UntiltNormPowerEqTiltNorm
