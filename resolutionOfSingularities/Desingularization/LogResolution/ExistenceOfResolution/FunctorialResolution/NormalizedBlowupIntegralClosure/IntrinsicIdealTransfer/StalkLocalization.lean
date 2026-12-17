import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.Pushout
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.StalkLocalization
universe u

open AlgebraicGeometry CategoryTheory TensorProduct

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth.comp_ringEquiv {R R' T T' : Type u} [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    {f : R →+* T} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth f) (e₁ : R' ≃+* R) (e₂ : T ≃+* T') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth ((e₂ : T →+* T').comp (f.comp (e₁ : R' →+* R))) := by
  obtain ⟨C, _, g, h, M, hg, hM, rfl⟩ := hf
  refine ⟨C, inferInstance, g.comp (e₁ : R' →+* R), (e₂ : T →+* T').comp h, M,
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective e₁.bijective) hg, ?_, by ext; rfl⟩
  letI : Algebra C T := h.toAlgebra
  letI : Algebra C T' := ((e₂ : T →+* T').comp h).toAlgebra
  haveI : IsLocalization M T := hM
  exact IsLocalization.isLocalization_of_algEquiv M (AlgEquiv.ofRingEquiv (f := e₂) (fun c => rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_of_atPrime {R₀ T₀ O O' : Type u} [CommRing R₀] [CommRing T₀] [CommRing O] [CommRing O']
    [Algebra R₀ T₀] [Algebra.Smooth R₀ T₀] [Algebra R₀ O] [Algebra T₀ O'] (p : Ideal R₀) [p.IsPrime]
    (q : Ideal T₀) [q.IsPrime] [IsLocalization.AtPrime O p] [IsLocalization.AtPrime O' q] (st : O →+* O')
    (hst : st.comp (algebraMap R₀ O) = (algebraMap T₀ O').comp (algebraMap R₀ T₀)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth st := by
  letI : Algebra O O' := st.toAlgebra
  letI : Algebra R₀ O' := (st.comp (algebraMap R₀ O)).toAlgebra
  haveI : IsScalarTower R₀ O O' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R₀ T₀ O' := IsScalarTower.of_algebraMap_eq' hst
  letI : Algebra T₀ (O ⊗[R₀] T₀) := Algebra.TensorProduct.rightAlgebra
  let hC : O ⊗[R₀] T₀ →ₐ[O] O' := Algebra.TensorProduct.lift (Algebra.ofId O O')
    (IsScalarTower.toAlgHom R₀ T₀ O') (fun _ _ => Commute.all _ _)
  have hCt : ∀ (o : O) (t : T₀), hC (o ⊗ₜ t) = algebraMap O O' o * algebraMap T₀ O' t := by
    intro o t; rw [Algebra.TensorProduct.lift_tmul]; rfl
  letI : Algebra (O ⊗[R₀] T₀) O' := hC.toRingHom.toAlgebra
  haveI : IsScalarTower T₀ (O ⊗[R₀] T₀) O' := IsScalarTower.of_algebraMap_eq fun t => by
    show algebraMap T₀ O' t = hC (1 ⊗ₜ t)
    rw [hCt, map_one, one_mul]
  haveI : IsScalarTower O (O ⊗[R₀] T₀) O' := IsScalarTower.of_algebraMap_eq fun o => by
    show algebraMap O O' o = hC (o ⊗ₜ 1)
    rw [hCt, map_one, mul_one]
  haveI : IsScalarTower R₀ (O ⊗[R₀] T₀) O' := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R₀ O' r = hC (algebraMap R₀ O r ⊗ₜ 1)
    rw [hCt, map_one, mul_one, ← IsScalarTower.algebraMap_apply]
  have hunits : IsLocalization (Algebra.algebraMapSubmonoid O' p.primeCompl) O' := by
    refine IsLocalization.of_le_isUnit_of_bijective ?_ ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [IsUnit.mem_submonoid_iff]
    show IsUnit (st (algebraMap R₀ O s))
    exact (IsLocalization.map_units O (⟨s, hs⟩ : p.primeCompl)).map st
  have hbig : Algebra.IsPushout R₀ O' O O' :=
    (Algebra.isLocalization_iff_isPushout p.primeCompl O).1 hunits
  have hright : Algebra.IsPushout T₀ O' (O ⊗[R₀] T₀) O' :=
    (Algebra.IsPushout.comp_iff R₀ T₀ O (O ⊗[R₀] T₀) (T := O') (T' := O')).1 hbig
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (O ⊗[R₀] T₀) q.primeCompl) O' :=
    (Algebra.isLocalization_iff_isPushout q.primeCompl O').2 hright.symm
  refine ⟨O ⊗[R₀] T₀, inferInstance, algebraMap O (O ⊗[R₀] T₀), hC.toRingHom, _,
    (RingHom.smooth_algebraMap).2 inferInstance, hloc, ?_⟩
  ext o
  show hC (o ⊗ₜ 1) = st o
  rw [hCt, map_one, mul_one]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_stalkMap {X Y : Scheme.{u}} (φ : X ⟶ Y) [Smooth φ] (x : X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth (φ.stalkMap x).hom := by
  obtain ⟨W₀, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ x) (U := ⊤) trivial
  obtain ⟨Y₀, hY, hxY, hYW⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := φ ⁻¹ᵁ W₀) hxW
  have hle : Y₀ ≤ φ ⁻¹ᵁ W₀ := hYW
  have hsm : (φ.appLE W₀ Y₀ hle).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth φ inferInstance ⟨W₀, hW⟩ ⟨Y₀, hY⟩ hle
  letI : Algebra Γ(Y, W₀) Γ(X, Y₀) := (φ.appLE W₀ Y₀ hle).hom.toAlgebra
  haveI : Algebra.Smooth Γ(Y, W₀) Γ(X, Y₀) := hsm
  letI : Algebra Γ(Y, W₀) (Y.presheaf.stalk (φ x)) := Y.presheaf.algebra_section_stalk ⟨φ x, hxW⟩
  letI : Algebra Γ(X, Y₀) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxY⟩
  haveI : IsLocalization.AtPrime (Y.presheaf.stalk (φ x)) (hW.primeIdealOf ⟨φ x, hxW⟩).asIdeal :=
    hW.isLocalization_stalk _
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hY.primeIdealOf ⟨x, hxY⟩).asIdeal :=
    hY.isLocalization_stalk _
  have hsq : φ.appLE W₀ Y₀ hle ≫ X.presheaf.germ Y₀ x hxY = Y.presheaf.germ W₀ (φ x) hxW ≫ φ.stalkMap x := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_of_atPrime (hW.primeIdealOf ⟨φ x, hxW⟩).asIdeal (hY.primeIdealOf ⟨x, hxY⟩).asIdeal _ ?_
  show (φ.stalkMap x).hom.comp (Y.presheaf.germ W₀ (φ x) hxW).hom =
    (X.presheaf.germ Y₀ x hxY).hom.comp (φ.appLE W₀ Y₀ hle).hom
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hsq]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.StalkLocalization
