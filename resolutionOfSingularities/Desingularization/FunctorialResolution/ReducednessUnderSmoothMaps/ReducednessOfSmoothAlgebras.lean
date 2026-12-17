import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Mathlib
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps

theorem isReduced_of_etale {P E : Type u} [CommRing P] [CommRing E] [Algebra P E]
    [IsNoetherianRing P] [IsReduced P] [Algebra.Etale P E] : IsReduced E := by
  classical
  have hfinP : Fintype (minimalPrimes P) := (minimalPrimes.finite_of_isNoetherianRing P).fintype
  have hprimeP : ∀ i : minimalPrimes P, (i.1).IsPrime := fun i => i.2.1.1
  let K : minimalPrimes P → Type u := fun i => FractionRing (P ⧸ i.1)
  let L : P →ₗ[P] ∀ i, K i := LinearMap.pi fun i => Algebra.linearMap P (K i)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : ∀ i : minimalPrimes P, x ∈ i.1 := by
      intro i
      have h1 : algebraMap P (FractionRing (P ⧸ i.1)) x = 0 := congr_fun hx i
      rw [IsScalarTower.algebraMap_apply P (P ⧸ i.1) (FractionRing (P ⧸ i.1)),
        IsFractionRing.to_map_eq_zero_iff] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hx0 : x ∈ sInf (minimalPrimes P) := by
      rw [Ideal.mem_sInf]
      intro p hp
      exact hmem ⟨p, hp⟩
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hx0
    obtain ⟨n, hn⟩ := hx0
    exact IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩
  have hred : ∀ i, IsReduced (E ⊗[P] K i) := by
    intro i
    have : IsReduced (FractionRing (P ⧸ i.1) ⊗[P] E) :=
      Algebra.FormallyUnramified.isReduced_of_field (FractionRing (P ⧸ i.1))
        (FractionRing (P ⧸ i.1) ⊗[P] E)
    exact isReduced_of_injective (Algebra.TensorProduct.comm P E (FractionRing (P ⧸ i.1)))
      (Algebra.TensorProduct.comm P E (FractionRing (P ⧸ i.1))).injective
  let f : E →+* ∀ i, E ⊗[P] K i :=
    RingHom.pi fun i => (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[P] K i)
  have hf : Function.Injective f := by
    have h : ⇑f = ⇑(TensorProduct.piRight P P E K) ∘ ⇑(L.lTensor E) ∘
        ⇑(TensorProduct.rid P E).symm := by
      funext x
      funext i
      simp [f, L, K]
    rw [h]
    exact (TensorProduct.piRight P P E K).injective.comp
      ((Module.Flat.lTensor_preserves_injective_linearMap L hL).comp
        (TensorProduct.rid P E).symm.injective)
  exact isReduced_of_injective f hf

theorem isReduced_of_smooth_of_noetherian {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  have hloc : ∀ x : s, IsReduced (Localization.Away x.1) := by
    intro x
    have hf : (algebraMap A (Localization.Away x.1)).IsStandardSmooth :=
      RingHom.isStandardSmooth_algebraMap.mpr (hstd x.1 x.2)
    obtain ⟨n, g, -, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hf
    let := g.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away x.1) := hg
    exact isReduced_of_etale (P := MvPolynomial (Fin n) A)
  exact isReduced_of_injective (algebraMap B (Π a : s, Localization.Away a.1))
    (Localization.algebraMap_injective_of_span_eq_top s hs)

theorem isReduced_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  have : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hA₀
  have : Module.Flat A₀ B₀ := Algebra.Smooth.flat A₀ B₀
  have hred : IsReduced (B₀ ⊗[A₀] A) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro D hD
    have : IsReduced D := isReduced_of_injective D.val Subtype.val_injective
    have : Algebra.FiniteType A₀ D := (Subalgebra.fg_iff_finiteType D).mp hD
    have : Algebra.FiniteType ℤ D := Algebra.FiniteType.trans (S := A₀) inferInstance inferInstance
    have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
    have : IsReduced (D ⊗[A₀] B₀) := isReduced_of_smooth_of_noetherian (A := D) (B := D ⊗[A₀] B₀)
    exact isReduced_of_injective (Algebra.TensorProduct.comm A₀ B₀ D).toRingHom
      (Algebra.TensorProduct.comm A₀ B₀ D).injective
  have : IsReduced (A ⊗[A₀] B₀) :=
    isReduced_of_injective (Algebra.TensorProduct.comm A₀ A B₀).toRingHom
      (Algebra.TensorProduct.comm A₀ A B₀).injective
  exact isReduced_of_injective e.toRingHom e.injective

theorem reduced_of_smooth_over_reduced : Desingularization.FunctorialResolution.Ingredients.ReducedOfSmoothOverReduced.{u} := by
  unfold Desingularization.FunctorialResolution.Ingredients.ReducedOfSmoothOverReduced
  intro X Y f hf hY
  have key : ∀ {R S : CommRingCat.{u}} (g : Spec S ⟶ Spec R), Smooth g → IsReduced (Spec R) →
      IsReduced (Spec S) := by
    intro R S g hg hR
    rw [affine_isReduced_iff] at hR ⊢
    have hφ : (Spec.preimage g).hom.Smooth := by
      rw [← HasRingHomProperty.Spec_iff (P := @Smooth), Spec.map_preimage]
      exact hg
    let := (Spec.preimage g).hom.toAlgebra
    have : Algebra.Smooth R S := hφ
    exact isReduced_of_smooth (A := R) (B := S)
  have hloc : ∀ {W : Scheme.{u}} {R : CommRingCat.{u}} (g : W ⟶ Spec R), Smooth g →
      IsReduced (Spec R) → IsReduced W := by
    intro W R g hg hR
    have : ∀ i, IsReduced (W.affineCover.X i) := fun i =>
      have : IsOpenImmersion (W.affineCover.f i) := W.affineCover.map_prop i
      key (W.affineCover.f i ≫ g)
        (HasRingHomProperty.comp_of_isOpenImmersion @Smooth (W.affineCover.f i) g hg) hR
    exact IsReduced.of_openCover (𝒰 := W.affineCover)
  have : ∀ i, IsReduced ((Y.affineCover.pullback₁ f).X i) := fun i =>
    have : IsOpenImmersion (Y.affineCover.f i) := Y.affineCover.map_prop i
    hloc (pullback.snd f (Y.affineCover.f i))
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback f (Y.affineCover.f i)) hf)
      (@isReduced_of_isOpenImmersion _ _ (Y.affineCover.f i) this hY)
  exact IsReduced.of_openCover (𝒰 := Y.affineCover.pullback₁ f)

end Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps
