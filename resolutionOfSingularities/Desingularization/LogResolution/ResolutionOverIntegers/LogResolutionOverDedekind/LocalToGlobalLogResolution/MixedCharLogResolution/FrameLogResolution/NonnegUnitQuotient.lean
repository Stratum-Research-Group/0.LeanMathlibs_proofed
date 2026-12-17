import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NatMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_nonneg_isUnitIn_div_zpow_of_le_spanIn {ξ : Subalgebra k K} [IsNoetherianRing ξ] {g : K} (hgξ : g ∈ ξ) (hg0 : g ≠ 0)
    (hgu : ¬ IsUnitIn ξ g) (hnon : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ spanIn ξ {g}) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n) := by
  by_contra hcon
  push Not at hcon
  let I : Ideal ξ := Ideal.span {⟨g, hgξ⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, ← LocalToricChart.isUnitIn_coe_iff]
    exact hgu
  have hall : ∀ n : ℕ, ∃ w ∈ ξ, x = w * g ^ n := by
    intro n
    induction n with
    | zero => exact ⟨x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨w, hw, hxw⟩ := ih
      have hwu : ¬ IsUnitIn ξ w := fun hu => hcon n (by positivity) (by
        rw [hxw, zpow_natCast, mul_div_assoc, div_self (pow_ne_zero _ hg0), mul_one]
        exact hu)
      obtain ⟨w', hw', hww'⟩ := LocalToricChart.mem_spanIn_singleton.1 (hnon w hw hwu)
      exact ⟨w', hw', by rw [hxw, hww', pow_succ]; ring⟩
  have hmem : (⟨x, hx⟩ : ξ) ∈ ⨅ n : ℕ, I ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨w, hw, hxw⟩ := hall n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw])⟩
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hmem
  exact hx0 (congrArg Subtype.val ((Submodule.mem_bot _).1 hmem))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
