import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOverMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.BaseChangeToDVR
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.BlowupBaseChangeToDVR
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StrictTransformsBlowupInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsAtOfFamilyAt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSheafDescentAlongCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.LocalCompletionClosedFiber

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isStrictNormalCrossingsFamilyAt_of_eq_on_mem {X : Scheme.{u}} {q : ℕ} (L L' : Fin q → TopologicalSpace.Closeds X) (x : X)
    (hmem : ∀ i, x ∈ L' i ↔ x ∈ L i) (heq : ∀ i, x ∈ L i → L' i = L i) (h : IsStrictNormalCrossingsFamilyAt X L x) :
    IsStrictNormalCrossingsFamilyAt X L' x := by
  obtain ⟨hreg, n, r, e, hr, hI⟩ := h
  refine ⟨hreg, n, r, ⟨fun i => e ⟨i.1, (hmem i.1).1 i.2⟩, fun i j hij => Subtype.ext ?_⟩, hr, fun i => ?_⟩
  · exact Subtype.mk.inj (e.injective hij)
  · have hi := hI ⟨i.1, (hmem i.1).1 i.2⟩
    rw [heq i.1 ((hmem i.1).1 i.2)]
    exact hi

theorem closure_diff_eq_of_isIrreducible {X : Type*} [TopologicalSpace X] {V F : Set X} (hV : IsClosed V) (hirr : IsIrreducible V)
    (hF : IsClosed F) {x : X} (hx : x ∈ V) (hxF : x ∉ F) : closure (V \ F) = V := by
  apply le_antisymm (closure_minimal Set.sdiff_subset hV)
  rw [Set.sdiff_eq]
  exact subset_closure_inter_of_isPreirreducible_of_isOpen hirr.isPreirreducible hF.isOpen_compl ⟨x, hx, hxF⟩

theorem preimageCloseds_strictTransform_pullback {Y Y' W₀ : Scheme.{u}} [IsNoetherian W₀] (c₀ : W₀ ⟶ Y) (g : Y' ⟶ Y) [Flat g]
    (Z D : TopologicalSpace.Closeds Y) :
    preimageCloseds (pullback.fst c₀ g) (strictTransform c₀ (Z : Set Y) (D : Set Y)) =
      strictTransform (pullback.snd c₀ g) (g.base ⁻¹' (Z : Set Y)) (g.base ⁻¹' (D : Set Y)) := by
  have hflatfst : Flat (pullback.fst c₀ g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback c₀ g).flip ‹Flat g›
  have hcomm : ∀ x, g.base ((pullback.snd c₀ g).base x) = c₀.base ((pullback.fst c₀ g).base x) := by
    intro x
    have hc := congrArg (fun k => k.base x) (pullback.condition (f := c₀) (g := g))
    simpa [Scheme.Hom.comp_base] using hc.symm
  have e : (pullback.snd c₀ g).base ⁻¹' (g.base ⁻¹' (D : Set Y) \ g.base ⁻¹' (Z : Set Y)) =
      (pullback.fst c₀ g).base ⁻¹' (c₀.base ⁻¹' (D : Set Y) \ c₀.base ⁻¹' (Z : Set Y)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, hcomm x]
  apply TopologicalSpace.Closeds.ext
  show (pullback.fst c₀ g).base ⁻¹' closure (c₀.base ⁻¹' ((D : Set Y) \ (Z : Set Y))) =
    closure ((pullback.snd c₀ g).base ⁻¹' (g.base ⁻¹' (D : Set Y) \ g.base ⁻¹' (Z : Set Y)))
  rw [e, Set.preimage_sdiff]
  exact ClosurePreimage.preimage_closure_diff_eq_closure_preimage _ (pullback.fst c₀ g).base.hom.continuous (Flat.generalizingMap _)
    (D.2.preimage c₀.base.hom.continuous) (Z.2.preimage c₀.base.hom.continuous)

theorem closedFiber_localCompletion_eq_preimage (hR : MapMaximalIdealCompletionAndResidueSurjective.{u}) (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {Y Y' : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of A)) (g : Y' ⟶ Y) (h : Y' ⟶ Spec (CommRingCat.of (CohenStructureAndGRings.LocalCompletion A)))
    (hw : g ≫ f = h ≫ Spec.map (CommRingCat.ofHom (algebraMap A (CohenStructureAndGRings.LocalCompletion A)))) :
    closedFiber h = g.base ⁻¹' closedFiber f := by
  ext y
  have hp := RegularBaseChange.mem_fiberOver_iff_eq_closedPoint (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal A) (hR A).1 f g h hw y
  show h.base y = closedPoint (CohenStructureAndGRings.LocalCompletion A) ↔ f.base (g.base y) = closedPoint A
  rw [← hp]
  exact ⟨fun h1 => PrimeSpectrum.ext h1, fun h1 => congrArg PrimeSpectrum.asIdeal h1⟩

theorem isClosed_closedFiber {S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A]
    (b : S ⟶ Spec (CommRingCat.of A)) : IsClosed (closedFiber b) :=
  (IsLocalRing.isClosed_singleton_closedPoint A).preimage b.base.hom.continuous

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.LocalCompletionClosedFiber
