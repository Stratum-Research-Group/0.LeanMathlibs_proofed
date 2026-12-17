import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.StalkIdealMaps
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AgreementModuloSliceEquation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.stalk_ideals_agree_modulo_slice_equation : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealsAgreeModuloSliceEquation.{u} := by
  intro Xy Y Y' Py ι y' f J1 J2 hsurj hker hE x hx
  have hfk : (Y.presheaf.germ ⊤ (ι y') trivial).hom f ∈ RingHom.ker (ι.stalkMap y').hom := by
    rw [hker]; exact Ideal.mem_span_singleton_self _
  have hsp : Py x ⤳ ι y' := by rw [hx]
  let fx := (Xy.presheaf.germ ⊤ x trivial).hom (Py.appTop f)
  let a : Y.presheaf.stalk (ι y') ⟶ Xy.presheaf.stalk x :=
    Y.presheaf.stalkSpecializes hsp ≫ Py.stalkMap x
  have hcomp : Y.presheaf.germ ⊤ (ι y') trivial ≫ a = Py.appTop ≫ Xy.presheaf.germ ⊤ x trivial := by
    have e1 := TopCat.Presheaf.germ_stalkSpecializes_assoc Y.presheaf (U := ⊤)
      (show ι y' ∈ (⊤ : Y.Opens) from trivial) hsp (Py.stalkMap x)
    have e2 := Scheme.Hom.germ_stalkMap Py ⊤ x (show Py x ∈ (⊤ : Y.Opens) from trivial)
    simp only [a]
    erw [e1, e2]
    rfl
  have ha : a.hom ((Y.presheaf.germ ⊤ (ι y') trivial).hom f) = fx := by
    rw [← CommRingCat.comp_apply, hcomp]
    rfl
  refine ⟨?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : x ∈ Py ⁻¹ᵁ Y.basicOpen f := by
      rw [Scheme.preimage_basicOpen]
      exact (Scheme.mem_basicOpen Xy (Py.app ⊤ f) x (show x ∈ Py ⁻¹ᵁ ⊤ from trivial)).2 hu
    have h2 : Py x ∈ Y.basicOpen f := h1
    rw [hx] at h2
    have h4 := ((Scheme.mem_basicOpen_top Y f (ι y')).1 h2).map (ι.stalkMap y').hom
    rw [RingHom.mem_ker.1 hfk] at h4
    exact not_isUnit_zero h4
  · let K : CommRingCat.{u} := CommRingCat.of (Xy.presheaf.stalk x ⧸ Ideal.span {fx})
    let π : Xy.presheaf.stalk x ⟶ K := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {fx}))
    let g0 : Y.presheaf.stalk (ι y') →+* K := π.hom.comp a.hom
    have hg0 : RingHom.ker (ι.stalkMap y').hom ≤ RingHom.ker g0 := by
      rw [hker, Ideal.span_le, Set.singleton_subset_iff]
      show g0 _ = 0
      simp only [g0, RingHom.comp_apply, ha, π]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    let ρ : Y'.presheaf.stalk y' ⟶ K :=
      CommRingCat.ofHom ((ι.stalkMap y').hom.liftOfSurjective hsurj ⟨g0, hg0⟩)
    have hρ : ι.stalkMap y' ≫ ρ = a ≫ π := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp]
      exact RingHom.liftOfSurjective_comp _ hsurj ⟨g0, hg0⟩
    have e1 : Xy.fromSpecStalk x ≫ Py = Spec.map (Py.stalkMap x) ≫
        Spec.map (Y.presheaf.stalkSpecializes hsp) ≫ Y.fromSpecStalk (ι y') := by
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have e2 : Y'.fromSpecStalk y' ≫ ι = Spec.map (ι.stalkMap y') ≫ Y.fromSpecStalk (ι y') :=
      (Scheme.SpecMap_stalkMap_fromSpecStalk ι).symm
    have cond : (Spec.map π ≫ Xy.fromSpecStalk x) ≫ Py =
        Spec.map ρ ≫ (Y'.fromSpecStalk y' ≫ ι) := by
      rw [Category.assoc, e1, e2, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
        ← Spec.map_comp_assoc, hρ]
      simp only [a, Category.assoc]
    let s := pullback.lift (Spec.map π ≫ Xy.fromSpecStalk x) (Spec.map ρ) cond
    have hst : s ≫ pullback.fst Py (Y'.fromSpecStalk y' ≫ ι) = Spec.map π ≫ Xy.fromSpecStalk x :=
      pullback.lift_fst _ _ _
    have hE' : J1.comap (Spec.map π ≫ Xy.fromSpecStalk x) =
        J2.comap (Spec.map π ≫ Xy.fromSpecStalk x) := by
      rw [← hst, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hE]
    have hm := congrArg (Ideal.comap π.hom) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.map_stalkIdeal_eq_of_comap_eq x π J1 J2 hE')
    have hsπ : Function.Surjective π.hom := Ideal.Quotient.mk_surjective
    rw [Ideal.comap_map_of_surjective _ hsπ, Ideal.comap_map_of_surjective _ hsπ] at hm
    have hk : Ideal.comap π.hom ⊥ = Ideal.span {fx} := by
      rw [← RingHom.ker_eq_comap_bot]
      exact Ideal.mk_ker
    rwa [hk] at hm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AgreementModuloSliceEquation
