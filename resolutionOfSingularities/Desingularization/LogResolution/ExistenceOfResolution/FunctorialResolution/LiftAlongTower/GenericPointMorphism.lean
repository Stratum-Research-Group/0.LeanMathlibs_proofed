import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.mem_nonZeroDivisors_of_flat {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    {a : R} (ha : a ∈ nonZeroDivisors R) : φ a ∈ nonZeroDivisors S := by
  let _ := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h1 : IsSMulRegular R a := by
    intro x y hxy
    have := (isRegular_iff_mem_nonZeroDivisors.mpr ha).1
    simpa [smul_eq_mul] using this hxy
  have h2 : IsSMulRegular S (φ a) := h1.of_flat
  rw [← isRegular_iff_mem_nonZeroDivisors]
  refine ⟨fun x y hxy => h2 (by simpa [smul_eq_mul] using hxy), fun x y hxy => h2 ?_⟩
  simpa [smul_eq_mul, mul_comm] using hxy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.isEffectiveCartier_comap_of_flat {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) (f : X ⟶ Y) [Flat f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap f) := by
  intro x
  obtain ⟨U, a, hxU, ha, hIU⟩ := hI (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) (u := f ⁻¹ᵁ U.1) hxU (f ⁻¹ᵁ U.1).2
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ U.1 := hVU
  refine ⟨⟨V, hV⟩, (f.appLE U.1 V e).hom a, hxV, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e) ha
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ e {a} hIU,
      Set.image_singleton]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (R : Type u) [CommRing R] [IsDomain R] :
    Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.instFlatGenericPointMorphism (R : Type u) [CommRing R] [IsDomain R] : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_section_of_finite (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {P : Scheme.{u}} [IsAffine P]
    (q : P ⟶ Spec (CommRingCat.of R)) [IsFinite q] (s : Spec (CommRingCat.of (FractionRing R)) ⟶ P)
    (hs : s ≫ q = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R) : ∃ l : Spec (CommRingCat.of R) ⟶ P, l ≫ q = 𝟙 _ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l = s := by
  set φ : CommRingCat.of R ⟶ Γ(P, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop with hφ
  have hq : q = P.isoSpec.hom ≫ Spec.map φ := by
    have h1 := Scheme.isoSpec_hom_naturality q
    rw [Scheme.isoSpec_Spec_hom] at h1
    rw [hφ, Spec.map_comp, ← Category.assoc, h1, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  have hfin : φ.hom.Finite := by
    have h2 : q.appTop.hom.Finite := IsFinite.finite_app q ⊤ (isAffineOpen_top _)
    rw [hφ, CommRingCat.hom_comp]
    exact RingHom.Finite.comp h2 (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.surjective)
  set σ : Γ(P, ⊤) ⟶ CommRingCat.of (FractionRing R) := Spec.preimage (s ≫ P.isoSpec.hom) with hσ
  have hφσ : φ ≫ σ = CommRingCat.ofHom (algebraMap R (FractionRing R)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hσ, Spec.map_preimage, Category.assoc, ← hq, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism]
  let _ : Algebra R Γ(P, ⊤) := φ.hom.toAlgebra
  have hint : ∀ a : Γ(P, ⊤), ∃ r : R, algebraMap R (FractionRing R) r = σ.hom a := by
    intro a
    have ha : IsIntegral R a := (RingHom.Finite.to_isIntegral hfin) a
    have hc : ∀ r : R, σ.hom (algebraMap R Γ(P, ⊤) r) = algebraMap R (FractionRing R) r := by
      intro r
      change σ.hom (φ.hom r) = _
      rw [← CommRingCat.comp_apply, hφσ]; rfl
    let σA : Γ(P, ⊤) →ₐ[R] FractionRing R := AlgHom.mk σ.hom hc
    have h3 : IsIntegral R (σA a) := ha.map σA
    exact IsIntegrallyClosed.isIntegral_iff.mp h3
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  let τf : Γ(P, ⊤) → R := fun a => (hint a).choose
  have hτf : ∀ a, algebraMap R (FractionRing R) (τf a) = σ.hom a := fun a => (hint a).choose_spec
  let τ : Γ(P, ⊤) →+* R :=
    { toFun := τf
      map_one' := hinj (by rw [hτf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hτf, map_mul, map_mul, hτf, hτf])
      map_zero' := hinj (by rw [hτf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hτf, map_add, map_add, hτf, hτf]) }
  have hφτ : φ ≫ CommRingCat.ofHom τ = 𝟙 _ := by
    ext r
    apply hinj
    change algebraMap R (FractionRing R) (τf (φ.hom r)) = algebraMap R (FractionRing R) r
    rw [hτf, ← CommRingCat.comp_apply, hφσ]; rfl
  have hτa : CommRingCat.ofHom τ ≫ CommRingCat.ofHom (algebraMap R (FractionRing R)) = σ := by
    ext a
    exact hτf a
  refine ⟨Spec.map (CommRingCat.ofHom τ) ≫ P.isoSpec.inv, ?_, ?_⟩
  · rw [hq, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, hφτ, Spec.map_id]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism, ← Category.assoc, ← Spec.map_comp, hτa, hσ, Spec.map_preimage, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.normalizedBlowup_lift {S W : Scheme.{u}} {π : W ⟶ S} {K : S.IdealSheafData} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : Spec (CommRingCat.of R) ⟶ S)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap g)) (k : Spec (CommRingCat.of (FractionRing R)) ⟶ W)
    (hk : k ≫ π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ g) : ∃ l : Spec (CommRingCat.of R) ⟶ W, l ≫ π = g ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l = k := by
  obtain ⟨B, b, ν, hb, hνb, hfin, -, -⟩ := hN
  obtain ⟨h, hh, -⟩ := hb.2 _ g hg
  have hgen : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.isEffectiveCartier_comap_of_flat hg _
  have hkν : k ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ h := by
    obtain ⟨_, -, hu⟩ := hb.2 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ g) hgen
    have e1 : (k ≫ ν) ≫ b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ g := by rw [Category.assoc, hνb, hk]
    have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ h) ≫ b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ g := by rw [Category.assoc, hh]
    exact (hu _ e1).trans (hu _ e2).symm
  obtain ⟨l', hl1, hl2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_section_of_finite R (pullback.snd ν h) (pullback.lift k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R) hkν)
    (pullback.lift_snd _ _ _)
  refine ⟨l' ≫ pullback.fst ν h, ?_, ?_⟩
  · rw [← hνb, Category.assoc, pullback.condition_assoc, ← Category.assoc, hl1, Category.id_comp, hh]
  · rw [← Category.assoc, hl2, pullback.lift_fst]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
