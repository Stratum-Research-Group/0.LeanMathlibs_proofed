import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceSubschemes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_slice_subscheme_of_immersion (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsLocallyClosedHypersurface.{u}) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceInheritsEtaleCoordinates.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsSliceSubscheme.{u} := by
  intro V Y a b ha hb m β hca hcb g hg
  obtain ⟨Y1, ι, hιi, hιq, hran, hloc⟩ := hI Y.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) (derivative g))
  obtain ⟨hred, hsa, hsb, β1, hea, heb⟩ :=
    hE V Y a b ha hb m β hca hcb g hg Y1 ι hιi (fun x => by rw [hran x]; rfl) hloc
  have := Y.separated
  have := Y.lft
  have := Y.qc
  refine ⟨⟨Y1, ι ≫ Y.s, hred, inferInstance, inferInstance, inferInstance⟩, ι, β1, hsa, hsb,
    hea, heb, ι.isEmbedding.injective,
    fun z z' h => ι.isEmbedding.isInducing.specializes_iff.1 h,
    fun x => by rw [hran x]; rfl, hloc⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceSubschemes
