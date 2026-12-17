import Desingularization.FunctorialResolution.LocalBaseChange.DensityUnderFlatMaps
import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

open LocalBaseChange

private theorem isNormalScheme_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [IsPreimmersion f] (hY : Ingredients.IsNormalScheme Y) : Ingredients.IsNormalScheme X := by
  intro x
  obtain ⟨h1, h2⟩ := hY (f x)
  have hflat : (f.stalkMap x).hom.Flat := Flat.stalkMap f x
  have hsurj : Function.Surjective (f.stalkMap x).hom := f.stalkMap_surjective x
  have hinj : Function.Injective (f.stalkMap x).hom := by
    letI := (f.stalkMap x).hom.toAlgebra
    haveI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hflat
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    haveI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective _ _
  let e := RingEquiv.ofBijective (f.stalkMap x).hom ⟨hinj, hsurj⟩
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

theorem local_base_change : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u} := by
  intro X T T' _ x q g h hsq
  obtain ⟨hgflat, hgpre⟩ := flat_isPreimmersion_of_isPullback_stalk hsq
  refine ⟨?_, ?_, fun Z hZ hZd => isNowhereDense_preimage_of_flat g hZ hZd⟩
  · intro Y f I hf
    haveI : IsProper f := NormalizedBlowupComposition.isProper_of_isNormalizedBlowup hf
    haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
    unfold Ingredients.IsNormalizedBlowup at hf ⊢
    obtain ⟨B, b, ν, hb, hνb, hνfin, hYn, U, hUd, hUiso, hUpre⟩ := hf
    let ν3 : pullback f g ⟶ pullback b g :=
      pullback.map f g b g ν (𝟙 T') (𝟙 T) (by simp [hνb]) (by simp)
    have hν3 : ν3 ≫ pullback.snd b g = pullback.snd f g := by
      simp only [ν3, pullback.map]
      rw [pullback.lift_snd, Category.comp_id]
    have hsq3 : IsPullback ν3 (pullback.fst f g) (pullback.fst b g) ν := by
      refine IsPullback.of_right ?_ (by simp only [ν3, pullback.map]; rw [pullback.lift_fst])
        (IsPullback.of_hasPullback b g).flip
      rw [hν3, hνb]
      exact (IsPullback.of_hasPullback f g).flip
    have hνsurj : Surjective ν := by
      have hd : Dense (Set.range ν) := by
        simpa [Set.image_univ] using Composition.dense_image_of_isIso_restrict ν U hUd dense_univ
      have hr : Set.range ν = Set.univ := by
        rw [← ν.isClosedMap.isClosed_range.closure_eq]
        exact hd.closure_eq
      exact ⟨Set.range_eq_univ.mp hr⟩
    haveI : IsFinite ν3 := MorphismProperty.of_isPullback hsq3.flip hνfin
    haveI : Surjective ν3 := MorphismProperty.of_isPullback hsq3.flip hνsurj
    have hd3 := dense_preimage_of_isPullback hsq3 U hUpre
    refine ⟨pullback b g, pullback.snd b g, ν3, isBlowup_pullback_of_flat T T' B b I g hb, hν3,
      inferInstance, isNormalScheme_of_flat_of_isPreimmersion (pullback.fst f g) hYn,
      (pullback.fst b g) ⁻¹ᵁ U, ?_, isIso_restrict_of_isPullback hsq3 U, hd3⟩
    exact ((Surjective.surj (f := ν3)).denseRange.dense_image ν3.continuous hd3).mono
      (Set.image_preimage_subset _ _)
  · intro N ν hν
    unfold Ingredients.IsNormalization at hν ⊢
    obtain ⟨hfin, hNn, U, hUd, hUiso, hUpre⟩ := hν
    haveI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
    have hsq := (IsPullback.of_hasPullback ν g).flip
    exact ⟨inferInstance, isNormalScheme_of_flat_of_isPreimmersion (pullback.fst ν g) hNn, g ⁻¹ᵁ U,
      dense_preimage_of_flat g U.isOpen hUd, isIso_restrict_of_isPullback hsq U,
      dense_preimage_of_isPullback hsq U hUpre⟩

end Desingularization.FunctorialResolution
