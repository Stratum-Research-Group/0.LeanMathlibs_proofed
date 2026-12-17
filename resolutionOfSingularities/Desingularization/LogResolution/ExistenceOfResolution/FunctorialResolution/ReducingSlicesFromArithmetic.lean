import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducingSlicesFromArithmetic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_coordinate_reducing_slice_of_arithmetic (hAr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsAdmissiblePolynomial) (hAv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceAvoidsPoint.{u}) (hGA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsMaximalSlicePoint.{u})
    (hGB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceMaximalityTransfers.{u}) (hSc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsSliceSubscheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsCoordinateReducingSlice.{u} := by
  intro p _ V Y a b ha hb m β hca hcb ξ hξ y hay hby hmxa hmxb W hWf
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsSlicingDatum p V Y a b m β ξ y := ⟨ha, hb, hca, hcb, hξ, hay, hby, hmxa, hmxb⟩
  obtain ⟨NA, hNA⟩ := hGA p V Y a b m β ξ y hD
  obtain ⟨NB, hNB⟩ := hGB p V Y a b m β ξ y hD
  choose Nw hNw using fun w => hAv Y.X (β ⟨0⟩) w
  obtain ⟨g, ⟨hmon, hpr, hN, hQ, hp⟩, hL⟩ := hAr p Fact.out
    (hWf.toFinset.image (fun w => ringChar (Y.X.residueField w))) (NA + NB + hWf.toFinset.sup Nw)
  obtain ⟨t, hyt, hat, hst, hmaxt⟩ := hNA g ⟨hmon, hpr, by omega, hQ, hp⟩
  obtain ⟨hbt, hmaxbt⟩ := hNB g ⟨hmon, hpr, by omega, hQ, hp⟩ t hyt hat hst hmaxt
  obtain ⟨Y1, ι, β1, hsa, hsb, hea, heb, hinj, -, hrange, hloc⟩ :=
    hSc V Y a b ha hb m β hca hcb g hmon
  obtain ⟨y1, rfl⟩ := (hrange t).2 hst
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g, Y1, ι, β1, y1, hsa, hsb, hea, heb, hat, hbt, ?_, ?_, hyt, ?_,
    (hloc y1).1, (hloc y1).2⟩
  · intro z hz hzs
    exact hinj (hmaxt (ι z) hz ((hrange _).1 ⟨z, rfl⟩) (hzs.map ι.continuous))
  · intro z hz hzs
    exact hinj (hmaxbt (ι z) hz ((hrange _).1 ⟨z, rfl⟩) (hzs.map ι.continuous))
  · intro w hw
    have hwm : w ∈ hWf.toFinset := hWf.mem_toFinset.2 hw
    have hle : Nw w ≤ hWf.toFinset.sup Nw := Finset.le_sup hwm
    refine hNw w g hmon (by omega) hQ (fun ℓ hℓ hc => hL ℓ ?_ hℓ)
    exact Finset.mem_image.2 ⟨w, hwm, ringChar.eq (Y.X.residueField w) ℓ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducingSlicesFromArithmetic
