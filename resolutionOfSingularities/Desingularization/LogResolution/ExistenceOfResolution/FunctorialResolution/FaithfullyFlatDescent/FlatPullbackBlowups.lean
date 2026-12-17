import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FlatPullbackBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_iso_comp {X Z Z' : Scheme.{u}} {π : Z ⟶ X} {I : X.IdealSheafData} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (e : Z' ≅ Z) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (e.hom ≫ π) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_iso hb.1 e
  · intro W g hg
    obtain ⟨k, hk, hk'⟩ := hb.2 W g hg
    refine ⟨k ≫ e.inv, by simp [hk], fun m hm => ?_⟩
    have h1 : m ≫ e.hom = k := hk' (m ≫ e.hom) (by simpa using hm)
    rw [← h1]
    simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_of_isPullback_flat {X X' Z Z' : Scheme.{u}} {π : Z ⟶ X} {π' : Z' ⟶ X'} {g : Z' ⟶ Z} {h : X' ⟶ X}
    {I : X.IdealSheafData} (sq : IsPullback g π' π h) [Flat h] (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (I.comap h) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_iso_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' Z π I h hb) sq.isoPullback
  rwa [sq.isoPullback_hom_snd] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalizedBlowup_iso_comp {S W W' : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (e : W' ≅ W)
    (hW' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (e.hom ≫ π) I := by
  obtain ⟨B, b, ν, hb, hνb, hfin, -, U, hUd, hUi, hUd'⟩ := hN
  refine ⟨B, b, e.hom ≫ ν, hb, by rw [Category.assoc, hνb], ?_, hW', U, hUd, ?_, ?_⟩
  · have : IsFinite ν := hfin
    infer_instance
  · rw [morphismRestrict_comp]
    have : IsIso (e.hom ∣_ ν ⁻¹ᵁ U) :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u})
        (isPullback_morphismRestrict e.hom _).flip (inferInstanceAs (IsIso e.hom))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this hUi
  · have h2 : (((e.hom ≫ ν) ⁻¹ᵁ U : W'.Opens) : Set W') = e.hom.base ⁻¹' ((ν ⁻¹ᵁ U : W.Opens) : Set W) := rfl
    rw [h2]
    exact hUd'.preimage e.hom.isOpenEmbedding.isOpenMap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalizedBlowup_of_isPullback_smooth {X X' W W' : Scheme.{u}} [IsLocallyNoetherian X] {π : W ⟶ X} {π' : W' ⟶ X'} {g : W' ⟶ W}
    {h : X' ⟶ X} {I : X.IdealSheafData} (sq : IsPullback g π' π h) [Smooth h] (hW' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W')
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π' (I.comap h) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalizedBlowup_iso_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' W π I h hN) sq.isoPullback hW'
  rwa [sq.isoPullback_hom_snd] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalScheme_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W := by
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := hN
  exact hn

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FlatPullbackBlowups
