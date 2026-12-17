import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisRingEquiv
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

theorem isSMulRegular_of_mul_eq_zero {T : Type*} [CommRing T] {r : T} (h : ∀ w : T, r * w = 0 → w = 0) :
    IsSMulRegular T r := by
  intro y z hyz
  simp only [smul_eq_mul] at hyz
  exact sub_eq_zero.1 (h _ (by rw [mul_sub, hyz, sub_self]))

theorem isSMulRegular_sub_mul {T : Type*} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] (π a g : T)
    (hπ : IsSMulRegular T π) (hπm : π ∈ maximalIdeal T) (hdom : IsDomain (T ⧸ Ideal.span {π}))
    (ha : Ideal.Quotient.mk (Ideal.span {π}) a ≠ 0) (ham : a ∈ maximalIdeal T) :
    IsSMulRegular T (π - a * g) := by
  classical
  apply isSMulRegular_of_mul_eq_zero
  intro w hw
  by_contra hw0
  have hne : Ideal.span {π} ≠ ⊤ := fun h => (mem_maximalIdeal _).1 hπm
    ((Ideal.span_singleton_eq_top).1 h)
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {π}) hne
  have hex : ∃ k, w ∉ Ideal.span {π} ^ k := by
    by_contra hall
    push Not at hall
    apply hw0
    have hmem : w ∈ ⨅ k : ℕ, Ideal.span {π} ^ k := Ideal.mem_iInf.2 hall
    rw [hK] at hmem
    exact hmem
  let k := Nat.find hex
  have hk0 : k ≠ 0 := by
    intro h0
    have hs := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h0, pow_zero, Ideal.one_eq_top] at hs
    exact hs Submodule.mem_top
  have hkm : w ∈ Ideal.span {π} ^ (k - 1) := by
    have hm := Nat.find_min hex (show k - 1 < k by omega)
    push Not at hm
    exact hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hkm
  obtain ⟨w', hw'⟩ := hkm
  have hw'n : w' ∉ Ideal.span {π} := by
    intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    apply Nat.find_spec hex
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨c, ?_⟩
    have e : π ^ k = π * π ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    show c * π ^ k = w
    rw [e, ← hw', ← hc]; ring
  have hfw' : (π - a * g) * w' = 0 := by
    apply hπ.pow (k - 1)
    show π ^ (k - 1) • ((π - a * g) * w') = π ^ (k - 1) • (0 : T)
    rw [smul_eq_mul, smul_eq_mul, mul_zero, ← hw, ← hw']; ring
  have hmod : Ideal.Quotient.mk (Ideal.span {π}) a * Ideal.Quotient.mk (Ideal.span {π}) g *
      Ideal.Quotient.mk (Ideal.span {π}) w' = 0 := by
    have hc := congrArg (Ideal.Quotient.mk (Ideal.span {π})) hfw'
    rw [map_mul, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self π), map_zero,
      map_mul] at hc
    linear_combination -hc
  have hw'0 : Ideal.Quotient.mk (Ideal.span {π}) w' ≠ 0 := fun h =>
    hw'n (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hg0 : Ideal.Quotient.mk (Ideal.span {π}) g = 0 := by
    rcases mul_eq_zero.1 hmod with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' ha
      · exact h'
    · exact absurd h hw'0
  obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hg0)
  have hu : IsUnit (1 - a * g') := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ ham))
  have h2 : π • ((1 - a * g') * w') = π • (0 : T) := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, ← hfw', ← hg']; ring
  have h3 := hπ h2
  rw [hu.mul_right_eq_zero] at h3
  exact hw'n (h3 ▸ zero_mem _)

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
