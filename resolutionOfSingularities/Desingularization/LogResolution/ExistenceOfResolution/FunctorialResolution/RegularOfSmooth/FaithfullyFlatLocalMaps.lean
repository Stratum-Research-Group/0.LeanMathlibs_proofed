import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isSchemeTheoreticallyDominant_of_flat_surjective_affine {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [Surjective g] [IsAffineHom g] :
    IsSchemeTheoreticallyDominant g := by
  rw [isSchemeTheoreticallyDominant_iff]
  ext U : 2
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot, Scheme.Hom.app_eq_appLE]
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen (g ⁻¹ᵁ U.1) := hU.preimage g
  have hflat : (g.appLE U.1 (g ⁻¹ᵁ U.1) le_rfl).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) g ‹_› U ⟨_, hV⟩ le_rfl
  have hsurj : Function.Surjective (PrimeSpectrum.comap (g.appLE U.1 (g ⁻¹ᵁ U.1) le_rfl).hom) := by
    intro p
    obtain ⟨x, hx⟩ := g.surjective (hU.fromSpec p)
    have hxV : x ∈ g ⁻¹ᵁ U.1 := by
      show g x ∈ U.1
      have hp : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
      rw [hU.range_fromSpec] at hp
      rw [hx]
      exact hp
    obtain ⟨q, hq⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxV
    refine ⟨q, ?_⟩
    apply hU.fromSpec.isOpenEmbedding.injective
    have := congr(($(IsAffineOpen.SpecMap_appLE_fromSpec g hU hV le_rfl)).base q)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [← hx, ← hq, ← this]
    rfl
  exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat, hsurj⟩).injective

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.map_comap_of_flat_surjective_affine {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [Surjective g] [IsAffineHom g]
    (J : Y.IdealSheafData) : (J.comap g).map g = J := by
  have : IsAffineHom (pullback.snd g J.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback g J.subschemeι) ‹_›
  have : IsSchemeTheoreticallyDominant (pullback.snd g J.subschemeι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isSchemeTheoreticallyDominant_of_flat_surjective_affine _
  rw [Scheme.IdealSheafData.map, ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc,
    Scheme.Hom.ker_comp_of_isIso, pullback.condition, Scheme.Hom.ker_comp,
    (pullback.snd g J.subschemeι).ker_eq_bot, Scheme.IdealSheafData.map_bot,
    Scheme.IdealSheafData.ker_subschemeι]

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) :
    IsPullback (R.localSchemeMap a w) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (a.f.stalkMap w)) := by
  have outer := (IsPullback.of_hasPullback ((R.T W).p j) (W.X.fromSpecStalk w)).paste_horiz
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1
  have h1 : R.localSchemeMap a w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R.map a j := pullback.lift_fst _ _ _
  have h2 : Spec.map (a.f.stalkMap w) ≫ V.X.fromSpecStalk (a.f w) = W.X.fromSpecStalk w ≫ a.f :=
    Scheme.SpecMap_stalkMap_fromSpecStalk a.f
  rw [← h1, ← h2] at outer
  exact outer.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : Flat (R.localSchemeMap a w) := by
  have := a.smooth
  have : Flat (Spec.map (a.f.stalkMap w)) := Flat.SpecMap_iff.mpr (Flat.stalkMap a.f w)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback R a w).flip this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : Surjective (R.localSchemeMap a w) := by
  have := a.smooth
  have hff : (a.f.stalkMap w).hom.FaithfullyFlat := by
    algebraize [(a.f.stalkMap w).hom]
    have : Module.FaithfullyFlat (V.X.presheaf.stalk (a.f w)) (W.X.presheaf.stalk w) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap a.f w) (a.f.toLRSHom.prop w)
    exact ‹RingHom.FaithfullyFlat _›
  have : Surjective (Spec.map (a.f.stalkMap w)) := ((flat_and_surjective_SpecMap_iff _).mpr hff).2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback R a w).flip this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isAffineHom_localSchemeMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : IsAffineHom (R.localSchemeMap a w) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback R a w).flip
    inferInstance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.map_comap_localSchemeMapOfEq {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (h : a.f w = ξ)
    (J : (R.localScheme V ξ).IdealSheafData) : (J.comap (R.localSchemeMapOfEq a w ξ h)).map (R.localSchemeMapOfEq a w ξ h) = J := by
  subst h
  show (J.comap (R.localSchemeMap a w)).map (R.localSchemeMap a w) = J
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap R a w
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap R a w
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isAffineHom_localSchemeMap R a w
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.map_comap_of_flat_surjective_affine _ J

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.faithful_at : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfulAt R := by
  intro X Y b y ξ hb _ _ J
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.map_comap_localSchemeMapOfEq R b y ξ hb J

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
