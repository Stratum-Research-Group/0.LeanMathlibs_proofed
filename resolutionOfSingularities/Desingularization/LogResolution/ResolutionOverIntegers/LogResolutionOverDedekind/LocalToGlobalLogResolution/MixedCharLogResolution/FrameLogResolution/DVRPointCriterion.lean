import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRPointLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

section
variable {ξ : Subalgebra k K} {g : K} (hgξ : g ∈ ξ) (hg0 : g ≠ 0) (hgu : ¬ IsUnitIn ξ g)
  (hall : ∀ y : K, y ≠ 0 → ∃ n : ℤ, IsUnitIn ξ (y / g ^ n))

include hgξ hgu hall in
theorem exists_isUnitIn_div_pow {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) : ∃ n : ℕ, IsUnitIn ξ (x / g ^ n) := by
  obtain ⟨n, hn⟩ := hall x hx0
  have h0 := nonneg_of_isUnitIn_div_zpow hgξ hgu hx hn
  refine ⟨n.toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  exact hn

include hgξ hg0 hgu hall in
theorem isDiscreteValuationRing_of_exists_isUnitIn_div_pow : IsDiscreteValuationRing ξ := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  have hval : ∀ x : ξ, x ≠ 0 → ∃ n : ℕ, ∃ u : ξˣ, (x : K) = (u : K) * g ^ n := by
    intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨n, hn⟩ := exists_isUnitIn_div_pow hgξ hgu hall x.2 hx0
    obtain ⟨u, hu⟩ := (LocalToricChart.isUnitIn_coe_iff ξ ⟨_, hn.1⟩).1 hn
    refine ⟨n, u, ?_⟩
    rw [hu]
    field_simp
  refine ⟨⟨g, hgξ⟩, ⟨fun h => hgu ((LocalToricChart.isUnitIn_coe_iff ξ ⟨g, hgξ⟩).2 h), ?_⟩, ?_⟩
  · intro a b hab
    have hab' : g = (a : K) * b := congrArg Subtype.val hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hg0 (congrArg Subtype.val hab)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hg0 (congrArg Subtype.val hab)
    obtain ⟨na, ua, hua⟩ := hval a ha0
    obtain ⟨nb, ub, hub⟩ := hval b hb0
    have hu : IsUnitIn ξ (g ^ ((1 : ℤ) - (na + nb : ℕ))) := by
      have key : g ^ ((1 : ℤ) - (na + nb : ℕ)) = (ua : K) * ub := by
        have hg' : g = (ua : K) * ub * g ^ (na + nb) := by
          calc g = (a : K) * b := hab'
            _ = (ua : K) * ub * g ^ (na + nb) := by rw [hua, hub]; ring
        rw [zpow_sub₀ hg0, zpow_one, zpow_natCast, div_eq_iff (pow_ne_zero _ hg0)]
        exact hg'
      rw [key]
      exact LocalToricChart.isUnitIn_mul ((LocalToricChart.isUnitIn_coe_iff ξ _).2 ua.isUnit)
        ((LocalToricChart.isUnitIn_coe_iff ξ _).2 ub.isUnit)
    have h1 := LocalToricChart.eq_zero_of_isUnitIn_zpow hgξ hgu hu
    rcases Nat.eq_zero_or_pos na with h | h
    · left
      have ha : a = (ua : ξ) := Subtype.ext (by rw [hua, h, pow_zero, mul_one])
      rw [ha]
      exact ua.isUnit
    · right
      have hnb : nb = 0 := by omega
      have hb : b = (ub : ξ) := Subtype.ext (by rw [hub, hnb, pow_zero, mul_one])
      rw [hb]
      exact ub.isUnit
  · intro x hx
    obtain ⟨n, u, hu⟩ := hval x hx
    exact ⟨n, u, Subtype.ext (by simp [hu, mul_comm])⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
