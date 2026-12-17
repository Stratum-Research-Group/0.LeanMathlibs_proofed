import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.CoordinateLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.OpenFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.PrimesContainingRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.MaximalSlicePoints
open AlgebraicGeometry CategoryTheory Polynomial Topology TopologicalSpace

universe u

section

local instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.isNoetherianRing_uLiftInt : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.noetherianSpace_intVariety (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : NoetherianSpace Y.X := by
  have := Y.lft
  have := Y.qc
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.s
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.s
  have : IsNoetherian Y.X := ⟨⟩
  infer_instance

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_maximal_slice_point : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsMaximalSlicePoint.{u} := by
  intro p _ V Y a b m β ξ y hD
  obtain ⟨-, -, hea, -, hchar, hay, -, hmaxa, -⟩ := hD
  have hopen : IsOpenMap (AffineSpace.homOfVector a β) := (AffineSpace.homOfVector a β).isOpenMap
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.noetherianSpace_intVariety Y
  obtain ⟨W, hW, hyW, hWf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_isOpen_fiber_specializes (a : Y.X → V.X) a.continuous ξ y hay hmaxa
  let L := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine a β ⟨0⟩ (Y.X.residueField y) (Y.X.fromSpecResidueField y)
  let k0 : Spec (Y.X.residueField y) := (IsLocalRing.closedPoint (Y.X.residueField y) : PrimeSpectrum _)
  let q : Spec (CommRingCat.of (Y.X.residueField y)[X]) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint β ⟨0⟩ (Y.X.residueField y) (Y.X.fromSpecResidueField y) k0
  have hq : L q = AffineSpace.homOfVector a β y := by
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint_comp a β ⟨0⟩ (Y.X.residueField y) (Y.X.fromSpecResidueField y)
    calc L q = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint β ⟨0⟩ (Y.X.residueField y) (Y.X.fromSpecResidueField y) ≫ L) k0 :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = (Y.X.fromSpecResidueField y ≫ AffineSpace.homOfVector a β) k0 := by rw [e]
      _ = AffineSpace.homOfVector a β y := by
          rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hO : IsOpen (L ⁻¹' (AffineSpace.homOfVector a β '' W)) := (hopen W hW).preimage L.continuous
  have hqO : q ∈ L ⁻¹' (AffineSpace.homOfVector a β '' W) := by
    rw [Set.mem_preimage, hq]; exact ⟨y, hyW, rfl⟩
  obtain ⟨_, ⟨F, rfl⟩, hqF, hFO⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqO hO
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hqF
    exact hqF
  refine ⟨F.natDegree, fun g hg => ?_⟩
  obtain ⟨hmon, -, hN, -, hirr⟩ := hg
  have hcharK : CharP (Y.X.residueField y) p := by
    subst hay; exact charP_of_injective_ringHom (a.residueFieldMap y).hom.injective p
  obtain ⟨P, hP, hgP, hFP, hdP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_prime_ideal_containing_simple_root p g hmon hirr F hF0 hN
  let Pt : Spec (CommRingCat.of (Y.X.residueField y)[X]) := ⟨P, hP⟩
  obtain ⟨t0, ht0W, ht0⟩ : Pt ∈ L ⁻¹' (AffineSpace.homOfVector a β '' W) := hFO hFP
  have hat0 : a t0 = ξ := by
    have e1 : a t0 = (AffineSpace.homOfVector a β ≫ 𝔸(ULift (Fin (m + 1)); V.X) ↘ V.X) t0 := by
      rw [AffineSpace.homOfVector_over]
    rw [e1, Scheme.Hom.comp_apply, ht0, ← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine_comp_structure, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hay]
  have key : ∀ (h : ℤ[X]) (x : Y.X) (Q : Spec (CommRingCat.of (Y.X.residueField y)[X])),
      AffineSpace.homOfVector a β x = L Q →
      (x ∈ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) h) ↔ Q ∈ PrimeSpectrum.basicOpen (h.map (Int.castRingHom _))) := by
    intro h x Q hx
    rw [← AffineSpace.homOfVector_appTop_coord a β ⟨0⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.mem_basicOpen_evalIntPolynomial_iff, hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine_mem_basicOpen_iff a β ⟨0⟩ _ _ h Q
  have ht0g : t0 ∉ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g) := by
    intro h; rw [key g t0 Pt ht0] at h; exact h hgP
  have ht0d : t0 ∈ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) (derivative g)) := by
    rw [key _ t0 Pt ht0]; exact hdP
  have hyt0 : y ⤳ t0 := hWf t0 ht0W hat0
  let Cs : Set Y.X := closure {y} ∩ (a ⁻¹' closure {ξ}) ∩ (Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g) : Set Y.X)ᶜ
  have hC : IsClosed Cs :=
    (isClosed_closure.inter (isClosed_closure.preimage a.continuous)).inter (Y.X.basicOpen _).isOpen.isClosed_compl
  have ht0C : t0 ∈ Cs :=
    ⟨⟨specializes_iff_mem_closure.1 hyt0, by rw [Set.mem_preimage, hat0]; exact subset_closure rfl⟩, ht0g⟩
  obtain ⟨t, htC, htt0, htmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_minimal_generalization_mem Cs hC t0 ht0C
  have hat : a t = ξ := by
    have h1 : a t ⤳ ξ := hat0 ▸ htt0.map a.continuous
    have h2 : ξ ⤳ a t := specializes_iff_mem_closure.2 htC.1.2
    exact (h1.antisymm h2).eq
  have htW : t ∈ W := htt0.mem_open hW ht0W
  refine ⟨t, specializes_iff_mem_closure.2 htC.1.1, hat, ⟨htC.2, htt0.mem_open (Y.X.basicOpen _).isOpen ht0d⟩, ?_⟩
  intro z hz hzs hzt
  have hzW : z ∈ W := hzt.mem_open hW htW
  exact htmax z ⟨⟨specializes_iff_mem_closure.1 (hWf z hzW hz), by
    rw [Set.mem_preimage, hz]; exact subset_closure rfl⟩, hzs.1⟩ hzt

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.MaximalSlicePoints
