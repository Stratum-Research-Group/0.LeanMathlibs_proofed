import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.FinitenessOfSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegrallyClosedLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.IntegralWeightZero
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.PresheafMaps
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.presheaf_map_injective_of_eq {Y : Scheme.{u}} {A B : Y.Opens} (h : A ≤ B) (e : A = B) :
    Function.Injective (Y.presheaf.map (homOfLE h).op) := by
  intro x y hxy
  have h' : B ≤ A := e.ge
  have := congrArg (Y.presheaf.map (homOfLE h').op) hxy
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) (x : Γ(Y, U)) :
    f.appLE U V e x = f'.appLE U V e' x := by
  subst hf
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.mem_range_of_isIntegral_away_of_normal {X : Scheme.{u}} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) {W : X.Opens} (hW : IsAffineOpen W)
    (τ : Γ(X, W)) (hτ : τ ∈ nonZeroDivisors Γ(X, W)) (x : Localization.Away τ)
    (hx : IsIntegral Γ(X, W) x) :
    x ∈ (algebraMap Γ(X, W) (Localization.Away τ)).range := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.integrallyClosed_away_of_localizations _ hτ ?_ x hx
  intro P hP
  let y : PrimeSpectrum Γ(X, W) := ⟨P, hP⟩
  have hy : hW.fromSpec y ∈ W := by
    have : hW.fromSpec.base y ∈ Set.range hW.fromSpec.base := ⟨y, rfl⟩
    rw [hW.range_fromSpec] at this
    exact this
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hW.fromSpec y, hy⟩
  exact ⟨X.presheaf.stalk (hW.fromSpec y), inferInstance, _, hW.isLocalization_stalk' y hy,
    (hX _).1, (hX _).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.PresheafMaps
