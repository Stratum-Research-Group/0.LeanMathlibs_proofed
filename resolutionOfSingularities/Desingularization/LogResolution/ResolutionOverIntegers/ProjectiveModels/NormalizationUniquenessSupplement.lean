import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniqueness
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Normalization
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniquenessSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.isIntegralElem_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) {x : B} (h : f.IsIntegralElem x) : (g.comp f).IsIntegralElem (g x) := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [← Polynomial.hom_eval₂, hx, map_zero]

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniquenessSupplement
