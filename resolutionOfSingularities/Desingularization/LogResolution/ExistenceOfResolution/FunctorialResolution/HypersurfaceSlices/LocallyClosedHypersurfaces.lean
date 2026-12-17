import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMapSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.LocallyClosedHypersurfaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_locally_closed_hypersurface : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsLocallyClosedHypersurface.{u} := by
  intro Y f w
  let U : Y.Opens := Y.basicOpen w
  let g : Γ(U.toScheme, ⊤) := U.ι.appTop f
  let I : U.toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})
  have hsupp : ∀ u : U.toScheme, u ∈ I.support ↔ u ∉ U.toScheme.basicOpen g := by
    intro u
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton]
    rfl
  have hbo : ∀ u : U.toScheme, u ∈ U.toScheme.basicOpen g ↔ U.ι u ∈ Y.basicOpen f := by
    intro u
    rw [show U.toScheme.basicOpen g = U.ι ⁻¹ᵁ Y.basicOpen f from
      (Scheme.preimage_basicOpen_top U.ι f).symm]
    rfl
  refine ⟨I.subscheme, I.subschemeι ≫ U.ι, inferInstance, inferInstance, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨z, rfl⟩
      have hz : I.subschemeι z ∈ I.support := by
        have h : I.subschemeι z ∈ (I.support : Set U.toScheme) := I.range_subschemeι ▸ ⟨z, rfl⟩
        exact h
      refine ⟨?_, ?_⟩
      · rw [Scheme.Hom.comp_apply, ← hbo]; exact (hsupp _).mp hz
      · rw [Scheme.Hom.comp_apply]; exact (U.ι_apply (I.subschemeι z)) ▸ (I.subschemeι z).2
    · rintro ⟨hxf, hxU⟩
      let u : U.toScheme := ⟨x, hxU⟩
      have hu : u ∈ I.support := (hsupp u).mpr (fun h => hxf ((hbo u).mp h))
      have hu' : u ∈ (I.support : Set U.toScheme) := hu
      rw [← I.range_subschemeι] at hu'
      obtain ⟨z, hz⟩ := hu'
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]; rfl⟩
  · intro z
    refine ⟨(I.subschemeι ≫ U.ι).stalkMap_surjective z, ?_⟩
    have hk := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_stalkMap_of_eq_ofIdealTop_span_singleton g I rfl z
    have e : ∀ a, ((I.subschemeι ≫ U.ι).stalkMap z).hom a =
        (I.subschemeι.stalkMap z).hom ((U.ι.stalkMap (I.subschemeι z)).hom a) := by
      intro a; erw [Scheme.Hom.stalkMap_comp]; rfl
    have e2 : RingHom.ker ((I.subschemeι ≫ U.ι).stalkMap z).hom =
        (RingHom.ker (I.subschemeι.stalkMap z).hom).comap (U.ι.stalkMap (I.subschemeι z)).hom := by
      ext a; rw [RingHom.mem_ker, e]; exact Iff.rfl
    rw [e2, hk]
    have hb : Function.Bijective (U.ι.stalkMap (I.subschemeι z)).hom :=
      ConcreteCategory.bijective_of_isIso _
    have hg : (U.toScheme.presheaf.germ ⊤ (I.subschemeι z) trivial).hom g =
        (U.ι.stalkMap (I.subschemeι z)).hom
          ((Y.presheaf.germ ⊤ (U.ι (I.subschemeι z)) trivial).hom f) := by
      exact (Scheme.Hom.germ_stalkMap_apply U.ι ⊤ (I.subschemeι z) trivial f).symm
    rw [hg, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_bijective _ hb]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.LocallyClosedHypersurfaces
