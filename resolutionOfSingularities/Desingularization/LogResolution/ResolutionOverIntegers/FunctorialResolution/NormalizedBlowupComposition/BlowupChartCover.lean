import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers

def sectionsEquivOpenSubscheme {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') :
    Γ(W, V) ≃+* Γ(O'.toScheme, O'.ι ⁻¹ᵁ V) :=
  have : IsIso (O'.ι.app V) := Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hV)
  (asIso (O'.ι.app V)).commRingCatIsoToRingEquiv

theorem sectionsEquivOpenSubscheme_apply {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') (x : Γ(W, V)) :
    sectionsEquivOpenSubscheme O' hV x = (O'.ι.app V).hom x := rfl

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers

end
