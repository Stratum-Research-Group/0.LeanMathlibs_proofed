import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.SmoothFibers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularParameterExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.NormalCrossingsUnderSmoothMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalCrossingsAt_comap_of_smooth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.GoodPointsComapSmooth.{u} := by
  intro X Y f hf ι B I y h
  obtain ⟨hreg, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, ⟨U, g, hxU, hg, hIU⟩, hsupp⟩ := h
  have := hreg
  have hfl : (f.stalkMap y).hom.Flat := Flat.stalkMap f y
  have hft : (f.stalkMap y).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f y
  have hfib := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.isRegularLocalRing_fiber_of_smooth f y
  algebraize [(f.stalkMap y).hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    (inferInstance : IsLocalHom (f.stalkMap y).hom)
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    Algebra.EssFiniteType.isNoetherianRing (X.presheaf.stalk (f y)) _
  obtain ⟨d, t, hreg', hspan, hdim'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.exists_regular_parameters_extension_of_flat hfib m z hz hdim
  refine ⟨hreg', m + d, Fin.append (fun i => (f.stalkMap y).hom (z i)) t, hspan, hdim', ?_, ?_, ?_⟩
  · refine ⟨fun n => Fin.castAdd d (σ ⟨n.1, n.2⟩), fun a b hab => ?_, fun n y' hy => ?_⟩
    · have := hσ (Fin.castAdd_injective _ _ hab)
      exact Subtype.ext (congrArg Subtype.val this)
    · have hy2 := hcol ⟨n.1, n.2⟩ (f y') (f.base.hom.map_specializes hy)
      have e := Scheme.Hom.stalkSpecializes_stalkMap_apply f y' y hy (z (σ ⟨n.1, n.2⟩))
      show f y' ∈ B n.1 ↔ ¬IsUnit (Y.presheaf.stalkSpecializes hy
        (Fin.append (fun i => (f.stalkMap y).hom (z i)) t (Fin.castAdd d (σ ⟨n.1, n.2⟩))))
      rw [Fin.append_left, hy2]
      have e' : Y.presheaf.stalkSpecializes hy ((f.stalkMap y).hom (z (σ ⟨n.1, n.2⟩))) =
          (f.stalkMap y').hom (X.presheaf.stalkSpecializes (f.base.hom.map_specializes hy) (z (σ ⟨n.1, n.2⟩))) :=
        e.symm
      rw [e', isUnit_map_iff (f.stalkMap y').hom]
  · obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (a := y) (u := f ⁻¹ᵁ U.1) hxU (f ⁻¹ᵁ U.1).2
    have e : (V : Y.Opens) ≤ f ⁻¹ᵁ U.1 := hVU
    refine ⟨⟨V, hV⟩, (f.appLE U.1 V e).hom g, hyV, ?_, ?_⟩
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.map_mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e) hg
    · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ e {g} hIU, Set.image_singleton]
  · intro y' hy hs
    exact hsupp (f y') (f.base.hom.map_specializes hy) (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hs)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.NormalCrossingsUnderSmoothMaps
