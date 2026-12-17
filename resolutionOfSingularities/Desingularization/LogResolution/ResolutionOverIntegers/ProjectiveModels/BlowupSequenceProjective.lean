import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveComposition

open Desingularization.LogResolution.ExistenceOfResolution

theorem isProjectiveOver_iso_hom_comp {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (e : Y ≅ X) (hf : IsProjectiveOver f) :
    IsProjectiveOver (e.hom ≫ f) := by
  obtain ⟨N, j, hj, hjf⟩ := hf
  exact ⟨N, e.hom ≫ j, inferInstance, by rw [Category.assoc, hjf]⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveComposition
