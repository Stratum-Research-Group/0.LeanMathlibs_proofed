import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.PrincipalOfPowerPrincipal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.ValuationRingSpans
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.PrincipalOfValuative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.normal_localization_at_maximal {W : Scheme.{u}} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) (U : W.affineOpens) (P : Ideal Γ(W, U.1))
    [P.IsMaximal] : IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  have hU : IsAffineOpen U.1 := U.2
  let y : Spec Γ(W, U.1) := (⟨P, inferInstance⟩ : PrimeSpectrum Γ(W, U.1))
  have hx : hU.fromSpec y ∈ U.1 := by
    have h1 : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  let _ := TopCat.Presheaf.algebra_section_stalk W.presheaf ⟨hU.fromSpec y, hx⟩
  have hloc : IsLocalization.AtPrime (W.presheaf.stalk (hU.fromSpec y)) P := hU.isLocalization_stalk' y hx
  let e : Localization.AtPrime P ≃ₐ[Γ(W, U.1)] W.presheaf.stalk (hU.fromSpec y) :=
    IsLocalization.algEquiv P.primeCompl _ _
  obtain ⟨hd, hic⟩ := hW (hU.fromSpec y)
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.window_ideal_power_principal_of_valuative (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.WindowIdealPowerValuativelyPrincipal.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.WindowIdealPowerPrincipalOnBlowup.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν w hw
  obtain ⟨d, U, g, hd, hwU, hg, hv⟩ := h s T hT Θ X J K hJ hA hK W ν hν w hw
  obtain ⟨_, _, _, _, _, _, hN, _⟩ := hν
  exact ⟨d, U, g, hd, hwU, hg,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_valuative (fun P _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.normal_localization_at_maximal hN U P) _ g hg hv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.window_ideal_principal_of_valuative (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.WindowIdealPowerValuativelyPrincipal.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowIdealPrincipalOnBlowup.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.window_ideal_principal_of_power_principal p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.window_ideal_power_principal_of_valuative p h)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.PrincipalOfValuative
