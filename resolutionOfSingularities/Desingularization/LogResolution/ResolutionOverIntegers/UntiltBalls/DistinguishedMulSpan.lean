import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma memSpanTeichmullerAdd_of_dvd_coeff_zero {π₀ c : O} {h' g : MvPowerSeries (Fin n) (WittVector p O)} (hc0 : c ≠ 0)
    (hc : c ∣ π₀)
    (hh' : IsRestricted V h') (hg : IsRestricted V g)
    (hdiv : ∀ I, c ∣ (WittVector.constantCoeff : WittVector p O →+* O)
      (MvPowerSeries.coeff I g)) :
    MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') c g := by
  have := UntiltDomain.isDomain V
  choose q hq using hdiv
  have hy0 : ∀ I, ∃ y, MvPowerSeries.coeff I g - WittVector.teichmuller p
      ((WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.coeff I g)) =
      (p : WittVector p O) * y := fun I => exists_eq_p_mul_of_coeff_zero_eq_zero (by rw [map_sub, coeff_zero_teichmuller, sub_self])
  choose y hy using hy0
  obtain ⟨t, ht⟩ := hc
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries (Fin n) (WittVector p O),
      ∀ I, MvPowerSeries.coeff I G = WittVector.teichmuller p (q I) :=
    ⟨fun I => WittVector.teichmuller p (q I), fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : MvPowerSeries (Fin n) (WittVector p O),
      ∀ I, MvPowerSeries.coeff I Y = y I :=
    ⟨fun I => y I, fun _ => rfl⟩
  have hgGY : g = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * G +
      algebraMap (WittVector p O) _ (p : WittVector p O) * Y := by
    ext I
    rw [map_add, coeff_algebraMap_mul, coeff_algebraMap_mul, hG, hY, ← hy I, hq I, map_mul]
    ring
  have hgK := isRestrictedMod_of_isRestricted V hg
  have hGr : IsRestricted V G := isRestricted_of_isRestrictedMod V (fun ϖ hϖ hv m => by
    have hcϖ : c * ϖ ≠ 0 := mul_ne_zero hc0 hϖ
    have hv' : V.v (c * ϖ) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hv
    refine (hgK _ hcϖ hv' 1).subset ?_
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    intro hmem
    apply hI
    have h1 := dvd_coeff_zero_of_mem_idealPPowTeichmuller (m := 0) hmem
    rw [hq I] at h1
    obtain ⟨d, hd⟩ := (mul_dvd_mul_iff_left hc0).1 h1
    rw [hG I, hd, map_mul]
    exact teichmuller_mul_mem_idealPPowTeichmuller ϖ m _)
  have hYr : IsRestricted V Y := isRestricted_of_isRestrictedMod V (fun ϖ hϖ hv m => by
    refine (hgK ϖ hϖ hv (m + 1)).subset ?_
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    intro hmem
    apply hI
    rw [hY I]
    apply mem_idealPPowTeichmuller_of_p_mul_mem_succ V hϖ
    rw [← hy I]
    refine sub_mem hmem ?_
    obtain ⟨d, hd⟩ := dvd_coeff_zero_of_mem_idealPPowTeichmuller hmem
    rw [hd, map_mul]
    exact teichmuller_mul_mem_idealPPowTeichmuller ϖ (m + 1) _)
  refine ⟨G + algebraMap (WittVector p O) _ (WittVector.teichmuller p t) * h' * Y, Y,
    isRestricted_add V hGr (isRestricted_mul V (isRestricted_mul V (isRestricted_algebraMap V _) hh') hYr), hYr, ?_⟩
  rw [hgGY, pSubTeichmullerMul, ht, map_mul, map_mul]
  ring

lemma ne_zero_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : ξ ≠ 0 := by
  have := UntiltDomain.isDomain V
  obtain ⟨a, w, -, hw, hξe⟩ := hξ
  intro h0
  rw [hξe] at h0
  have hc := congrArg (WittVector.constantCoeff : WittVector p O →+* O) h0
  rw [map_add, map_mul, coeff_zero_teichmuller, coeff_zero_p, zero_mul, add_zero, map_zero] at hc
  rw [hc, WittVector.teichmuller_zero, zero_add] at h0
  exact WittVector.p_nonzero p O (hw.mul_left_eq_zero.1 h0)

lemma mem_span_teichmuller_of_distinguished_mul_mem (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : O}
    (he : e ≠ 0) {z : WittVector p O}
    (hz : ξ * z ∈ Ideal.span {WittVector.teichmuller p e}) :
    z ∈ Ideal.span {WittVector.teichmuller p e} := by
  have := UntiltDomain.isDomain V
  obtain ⟨h1, h2, -, -, h5, -⟩ := hN ξ hξ
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hz
  have hu : untiltNorm V ξ (y * WittVector.teichmuller p e) = 0 :=
    (h5 _).2 (by rw [hy]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [h2, h1] at hu
  have hy0 : untiltNorm V ξ y = 0 := by
    rcases mul_eq_zero.1 hu with h | h
    · exact h
    · exact absurd (V.eq_zero e h) he
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton'.1 ((h5 y).1 hy0)
  have : z = y' * WittVector.teichmuller p e := by
    apply mul_left_cancel₀ (ne_zero_of_isDistinguished V hξ)
    rw [← hy, ← hy']
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
