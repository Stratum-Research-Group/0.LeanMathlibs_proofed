import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalizationQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

set_option synthInstance.maxHeartbeats 400000 in
theorem extensionLocalQuotientEquiv_of_chartDecomposition (hD : ExtensionChartDecomposition.{u}) : ExtensionLocalQuotientEquiv.{u} := by
  intro k K _ _ _ R S f g d e hS hf hg hg0 hde hsat h P _ hu huP Q _ hQ
  obtain ⟨-, hdec, hker⟩ := hD R S f g d e hS hf hg hg0 hde hsat
  let ι : adjoinFractions R S g →+* adjoinFractions (adjoinFractions R S g) {f} (g ^ e) :=
    (Subalgebra.inclusion h).toRingHom
  let uu : adjoinFractions (adjoinFractions R S g) {f} (g ^ e) := ⟨f / g ^ e, hu⟩
  have hdec' : ∀ x, ∃ b y, x = ι b + uu * y := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, y, hy, hxy⟩ := hdec x hx
    exact ⟨⟨r, hr⟩, ⟨y, hy⟩, Subtype.ext hxy⟩
  have hker' : ∀ b, b ∈ saturationKernelIdeal R (adjoinFractions R S g) f g ↔ ∃ y, ι b = uu * y := by
    intro b
    constructor
    · intro hb
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, hxy⟩ := (hker x x.2).2 hx
        exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨c, hc⟩ := hy
        exact ⟨a + c, by rw [map_add, ha, hc, mul_add]⟩
      | smul a x _ hx =>
        obtain ⟨c, hc⟩ := hx
        exact ⟨ι a * c, by rw [smul_eq_mul, map_mul, hc]; ring⟩
    · rintro ⟨y, hy⟩
      exact Ideal.subset_span ((hker b b.2).1 ⟨y, y.2, congrArg Subtype.val hy⟩)
  exact LocalizationQuotientSpan.exists_ringEquiv_localization_quotient_span ι uu _ hdec' hker' P huP Q hQ

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
