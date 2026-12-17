import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution

theorem cover_le : Desingularization.FunctorialResolution.Ingredients.IdealSheafLeOfCover.{u} := by
  intro X ι T e he hcov I J H
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun i => ⟨(e i) ''ᵁ ⊤, by
      haveI := he i
      exact (isAffineOpen_top _).image_of_isOpenImmersion (e i)⟩) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⋃ i, Set.range (e i).base := by rw [hcov]; trivial
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨y, trivial, rfl⟩⟩
  · intro i
    haveI := he i
    have h1 := Scheme.IdealSheafData.le_def.mp (H i) ⟨⊤, isAffineOpen_top _⟩
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h1
    have hs : Function.Surjective ((e i).appIso ⊤).inv.hom :=
      ((e i).appIso ⊤).commRingCatIsoToRingEquiv.symm.surjective
    have h2 := Ideal.map_mono (f := ((e i).appIso ⊤).inv.hom) h1
    rwa [Ideal.map_comap_of_surjective _ hs, Ideal.map_comap_of_surjective _ hs] at h2

end Desingularization.FunctorialResolution
