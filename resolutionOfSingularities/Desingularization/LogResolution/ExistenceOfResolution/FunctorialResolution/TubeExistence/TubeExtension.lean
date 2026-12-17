import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.MapsOfChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.UntiltRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_extension (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelationExtends.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ O₁ _ _ _ V₁ O₃ _ _ _ V₃ f hf w y h
  obtain ⟨j, τb, hj, hc, hcW, hcY⟩ := h
  have hj3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isChartUntiltPoint_map V₁ V₃ f hf χ j hj
  refine ⟨(WittVector.map f).comp j, f.comp τb, hj3,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.corr_map V₁ V₃ f hf χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hc, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltPoint_map V₁ f χ j]
    obtain ⟨P', hP', hcl⟩ := hcW
    refine ⟨Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f (j (χ.C.equation p)))) ≫ P',
      by rw [Category.assoc, hP'], fun x hx => ?_⟩
    rw [Scheme.Hom.comp_apply]
    exact hcl _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isClosed_singleton_spec_untiltRingMap V₁ V₃ f hf _ hj.2 hj3.2 x hx)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.tilt_pt_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isCentre_spec_map_comp V₁ V₃ f hf _ _ y hcY

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeExtension
