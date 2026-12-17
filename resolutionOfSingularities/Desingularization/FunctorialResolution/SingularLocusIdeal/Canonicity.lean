import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.FunctorialResolution.SingularLocusUnderSmoothMaps
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial
open scoped TensorProduct

universe u

namespace Desingularization.FunctorialResolution.SingularLocusIdeal

theorem map_isRadical_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B]
    (I : Ideal A) (hI : I.IsRadical) : (I.map (algebraMap A B)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hI ⊢
  have : Algebra.Smooth (A ⧸ I) ((A ⧸ I) ⊗[A] B) := Algebra.Smooth.baseChange A B (A ⧸ I)
  have : _root_.IsReduced ((A ⧸ I) ⊗[A] B) :=
    Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := A ⧸ I)
  let e : (B ⧸ I.map (algebraMap A B)) ≃+* (A ⧸ I) ⊗[A] B :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B (A ⧸ I)).toRingEquiv
  exact isReduced_of_injective e.toRingHom e.injective

lemma span_vanishing_eq (X : Scheme.{u}) (S : Set X) :
    Ideal.span {f : Γ(X, ⊤) | S ⊆ X.zeroLocus (U := ⊤) {f}} =
      PrimeSpectrum.vanishingIdeal (X.toSpecΓ '' S) := by
  have h : {f : Γ(X, ⊤) | S ⊆ X.zeroLocus (U := ⊤) {f}} =
      (PrimeSpectrum.vanishingIdeal (X.toSpecΓ '' S) : Set Γ(X, ⊤)) := by
    ext f
    change S ⊆ X.zeroLocus (U := ⊤) {f} ↔ f ∈ PrimeSpectrum.vanishingIdeal (X.toSpecΓ '' S)
    rw [PrimeSpectrum.mem_vanishingIdeal, ← Scheme.toSpecΓ_preimage_zeroLocus]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 (h hx) (Set.mem_singleton f)
    · intro h x hx
      exact (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 (h _ ⟨x, hx, rfl⟩))
  rw [h, Ideal.span_eq]

end Desingularization.FunctorialResolution.SingularLocusIdeal

namespace Desingularization.FunctorialResolution

private lemma map_vanishingIdeal_of_smooth {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Smooth) (T : Set (PrimeSpectrum A)) (hT : IsClosed T) :
    (PrimeSpectrum.vanishingIdeal T).map φ =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap φ ⁻¹' T) := by
  let : Algebra A B := φ.toAlgebra
  have : Algebra.Smooth A B := hφ
  have hZI : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal T : Set A) = T := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hT.closure_eq]
  have hIrad : (PrimeSpectrum.vanishingIdeal T).IsRadical := by
    have h := PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (PrimeSpectrum.vanishingIdeal T)
    rw [hZI] at h
    rw [h]
    exact Ideal.radical_isRadical _
  have hmap : ((PrimeSpectrum.vanishingIdeal T).map (algebraMap A B)).IsRadical :=
    SingularLocusIdeal.map_isRadical_of_smooth _ hIrad
  rw [RingHom.algebraMap_toAlgebra] at hmap
  have hR : PrimeSpectrum.comap φ ⁻¹' T =
      PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal T).map φ : Set B) := by
    conv_lhs => rw [← hZI]
    rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span]
    rfl
  rw [hR, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hmap.radical]

open SingularLocusIdeal in
theorem singular_locus_ideal_canonical : Ingredients.SingularLocusIdealSmoothStable.{u} := by
  intro k _ _ p _ _ j R W Y hW hY b
  have hZ : IsClosed (R.singularImage W) := SmoothBaseChangeOfTower.singularLocus_closed R W
  have hpre : R.singularImage Y = b.f ⁻¹' R.singularImage W := singularLocus_eq_preimage_smooth R b
  set φ := CommRingCat.Hom.hom (Scheme.Hom.appTop b.f)
  have hsm : φ.Smooth := HasRingHomProperty.iff_of_isAffine.mp b.smooth
  unfold singularLocusIdeal
  rw [span_vanishing_eq, span_vanishing_eq, hpre]
  set T := W.scheme.toSpecΓ '' R.singularImage W
  have hT : IsClosed T := (Scheme.Hom.homeomorph W.scheme.toSpecΓ).isClosed_image.mpr hZ
  have hnat : ∀ y, W.scheme.toSpecΓ (b.f y) = PrimeSpectrum.comap φ (Y.scheme.toSpecΓ y) := by
    intro y
    have h := congrArg (fun g : Y.scheme ⟶ Spec Γ(W.scheme, ⊤) => g y) (Scheme.toSpecΓ_naturality b.f)
    exact h
  have hinjW : Function.Injective W.scheme.toSpecΓ :=
    (Scheme.Hom.homeomorph W.scheme.toSpecΓ).injective
  have hsurjY : Function.Surjective Y.scheme.toSpecΓ :=
    (Scheme.Hom.homeomorph Y.scheme.toSpecΓ).surjective
  have hpre' : Y.scheme.toSpecΓ ⁻¹' (PrimeSpectrum.comap φ ⁻¹' T) = b.f ⁻¹' R.singularImage W := by
    ext y
    have h1 : y ∈ Y.scheme.toSpecΓ ⁻¹' (PrimeSpectrum.comap φ ⁻¹' T) ↔
        W.scheme.toSpecΓ (b.f y) ∈ T := by
      rw [hnat]
      exact Iff.rfl
    exact h1.trans hinjW.mem_set_image
  have himg : Y.scheme.toSpecΓ '' (b.f ⁻¹' R.singularImage W) = PrimeSpectrum.comap φ ⁻¹' T := by
    rw [← hpre']
    exact Set.image_preimage_eq _ hsurjY
  refine (map_vanishingIdeal_of_smooth _ hsm _ hT).trans ?_
  exact congrArg PrimeSpectrum.vanishingIdeal himg.symm

end Desingularization.FunctorialResolution
