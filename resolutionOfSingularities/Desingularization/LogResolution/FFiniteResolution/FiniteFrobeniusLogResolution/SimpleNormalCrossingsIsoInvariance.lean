import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

theorem isSimpleNormalCrossingsAt_of_isIso_restrict {X W : Scheme.{u}} (π : W ⟶ X) (D : Set X) (U V : X.Opens)
    (hU : ∀ x : X, x ∈ U ↔ x ∉ D ∧ IsRegularLocalRing (X.presheaf.stalk x))
    (hW : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U)) [IsIso (π ∣_ V)] :
    ∀ x ∈ V, StrictLogResolution.IsSimpleNormalCrossingsAt X D x := by
  intro x hx
  let g := (π ⁻¹ᵁ V).ι
  have hcomp : g ≫ π = (π ∣_ V) ≫ V.ι := (morphismRestrict_ι π V).symm
  have hf : IsOpenImmersion (g ≫ π) := by rw [hcomp]; infer_instance
  have hiso : ∀ y : (π ⁻¹ᵁ V).toScheme, IsIso (π.stalkMap (g y)) := by
    intro y
    have h1 : IsIso ((g ≫ π).stalkMap y) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ h1
  have hsurj : ∀ x ∈ V, ∃ y : (π ⁻¹ᵁ V).toScheme, π (g y) = x := by
    intro x hx
    obtain ⟨y, hy⟩ := (π ∣_ V).surjective ⟨x, hx⟩
    refine ⟨y, ?_⟩
    have := morphismRestrict_base_coe π V y
    rw [hy] at this
    exact this.symm
  have hgen : ∀ (y : (π ⁻¹ᵁ V).toScheme) (x' : X), x' ⤳ π (g y) →
      ∃ y' : (π ⁻¹ᵁ V).toScheme, π (g y') = x' ∧ y' ⤳ y := by
    intro y x' h
    have hr : x' ∈ Set.range (g ≫ π) :=
      h.mem_open (g ≫ π).isOpenEmbedding.isOpen_range ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := hr
    change π (g y') = x' at hy'
    refine ⟨y', hy', ?_⟩
    rw [← (g ≫ π).isOpenEmbedding.toIsInducing.specializes_iff]
    change π (g y') ⤳ π (g y)
    rw [hy']; exact h
  obtain ⟨y, rfl⟩ := hsurj x hx
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := hW (g y)
  have := hiso y
  let e : X.presheaf.stalk (π (g y)) ≃+* W.presheaf.stalk (g y) :=
    (asIso (π.stalkMap (g y))).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h2 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h2, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro x' h
    obtain ⟨y', rfl, hy'⟩ := hgen y x' h
    have hw : g y' ⤳ g y := hy'.map g.base.hom.continuous
    have := hiso y'
    let e' : X.presheaf.stalk (π (g y')) ≃+* W.presheaf.stalk (g y') :=
      (asIso (π.stalkMap (g y'))).commRingCatIsoToRingEquiv
    have hreg' : IsRegularLocalRing (X.presheaf.stalk (π (g y'))) := by
      obtain ⟨hr, -⟩ := hW (g y')
      exact IsRegularLocalRing.of_ringEquiv e'.symm
    have hD : π (g y') ∉ D ↔ g y' ∈ π ⁻¹ᵁ U := by
      change _ ↔ π (g y') ∈ U
      rw [hU]; exact ⟨fun h => ⟨h, hreg'⟩, fun h => h.1⟩
    rw [hD, hu (g y') hw]
    have key := π.stalkSpecializes_stalkMap_apply (g y') (g y) hw (∏ i ∈ s, e.symm (z i))
    have hprod : π.stalkMap (g y) (∏ i ∈ s, e.symm (z i)) = ∏ i ∈ s, z i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e.apply_symm_apply (z i)
    rw [hprod] at key
    rw [← key]
    exact isUnit_map_iff e' _

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
