import Desingularization.FunctorialResolution.LocalChoice.ReductionToLocalConditions
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

lemma isSchemeTheoreticallyDominant_of_flat_surjective_affine {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [Surjective g] [IsAffineHom g] :
    IsSchemeTheoreticallyDominant g := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot]
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine (g ⁻¹ᵁ U.1).toScheme := U.2.preimage g
  have : Surjective (g ∣_ U.1) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹_› U.1
  have hinj := ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (g ∣_ U.1)).mp
    ⟨inferInstance, inferInstance⟩).injective
  simp only [Scheme.Hom.appTop, morphismRestrict_app'] at hinj
  have key : ∀ (A : Y.Opens) (B : X.Opens) (e : B ≤ g ⁻¹ᵁ A), A = U.1 → B = g ⁻¹ᵁ U.1 →
      Function.Injective (g.appLE A B e) → Function.Injective (g.app U.1) := by
    rintro A B e rfl rfl h
    rwa [Scheme.Hom.app_eq_appLE]
  exact key _ _ _ (by simp) (by simp) hinj

lemma map_comap_of_flat_surjective_affine {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [Surjective g] [IsAffineHom g]
    (J : Y.IdealSheafData) : (J.comap g).map g = J := by
  have hsq := IsPullback.of_hasPullback g J.subschemeι
  have : Flat (pullback.snd g J.subschemeι) := MorphismProperty.of_isPullback (P := @Flat) hsq ‹_›
  have : Surjective (pullback.snd g J.subschemeι) :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq ‹_›
  have : IsAffineHom (pullback.snd g J.subschemeι) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hsq ‹_›
  have hker : (pullback.snd g J.subschemeι).ker = ⊥ :=
    (isSchemeTheoreticallyDominant_of_flat_surjective_affine (pullback.snd g J.subschemeι)).ker_eq_bot
  rw [Scheme.IdealSheafData.map, ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc,
    pullback.condition, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp, hker,
    Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]

namespace FunctorialBlowupTower

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma localMap_isPullback {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) :
    IsPullback (R.localSchemeMap a w) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (a.f.stalkMap w)) := by
  have hB := (R.map_isPullback_unique a j).1
  have hA := IsPullback.of_hasPullback ((R.T W).toBase j) (W.scheme.fromSpecStalk w)
  have hC := IsPullback.of_hasPullback ((R.T V).toBase j) (V.scheme.fromSpecStalk (a.f w))
  have hout := hA.paste_horiz hB
  refine IsPullback.of_right ?_ ?_ hC
  · have e : R.localSchemeMap a w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R.map a j := by
      exact pullback.lift_fst _ _ _
    rw [e, Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact hout
  · exact pullback.lift_snd _ _ _

lemma flat_localMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) : Flat (R.localSchemeMap a w) := by
  have : Smooth a.f := a.smooth
  have : Flat (Spec.map (a.f.stalkMap w)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact Flat.stalkMap a.f w
  exact MorphismProperty.of_isPullback (P := @Flat) (R.localMap_isPullback a w).flip this

lemma surjective_localMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) : Surjective (R.localSchemeMap a w) := by
  have : Smooth a.f := a.smooth
  have hfl : (a.f.stalkMap w).hom.Flat := Flat.stalkMap a.f w
  have hff : (a.f.stalkMap w).hom.FaithfullyFlat := by
    algebraize [(a.f.stalkMap w).hom]
    exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ hfl (a.f.toLRSHom.prop w)
  have : Surjective (Spec.map (a.f.stalkMap w)) := ((flat_and_surjective_SpecMap_iff _).mpr hff).2
  exact MorphismProperty.of_isPullback (P := @Surjective) (R.localMap_isPullback a w).flip this

lemma isAffineHom_localMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) : IsAffineHom (R.localSchemeMap a w) := by
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) (R.localMap_isPullback a w).flip
    inferInstance

lemma map_comap_localMapAt {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) (ξ : V.scheme) (h : a.f w = ξ)
    (J : (R.localScheme V ξ).IdealSheafData) : (J.comap (R.localSchemeMapOfEq a w ξ h)).map (R.localSchemeMapOfEq a w ξ h) = J := by
  subst h
  have := R.flat_localMap a w
  have := R.surjective_localMap a w
  have := R.isAffineHom_localMap a w
  exact map_comap_of_flat_surjective_affine (R.localSchemeMap a w) J

end FunctorialBlowupTower

theorem map_comap_identity : Ingredients.MapComapIdentity.{u} := by
  unfold Ingredients.MapComapIdentity LocalChoice.MapComapIdentity
  intro k _ _ p _ _ j R X Y b y ξ hb _ _ J
  exact R.map_comap_localMapAt b y ξ hb J

end Desingularization.FunctorialResolution
