import Desingularization.BlowupProperness.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StrictLogResolutionFFiniteDefs

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem strictLogResolutionTheorem_of_strictLogResolutionOfFFiniteBoundary (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictLogResolutionOfFFiniteBoundary.{u}) (hP : BlowupProperTheorem.{u}) :
    StrictLogResolutionTheorem.{u} := by
  intro X _ hQ hR B hS hB hF
  obtain ⟨J, W, π, h1, h2, h3, h4, h5, h6⟩ := h X hQ hR B hS hB hF
  exact ⟨J, W, π, h1, h2, hP X W π J h2, h3, h4, h5, h6⟩

end Desingularization
