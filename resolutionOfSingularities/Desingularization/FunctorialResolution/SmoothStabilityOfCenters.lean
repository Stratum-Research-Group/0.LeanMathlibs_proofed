import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.FunctorialResolution.NormalizedBlowupsUnderSmoothBaseChange
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

theorem normalized_tower_center_smooth_stable : Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenterSmoothStable.{u} := by
  intro k _ _ p _ _ j R W W' _ _ 𝔞 b h
  obtain ⟨N, ν, hfin, -, ⟨U, hUd, hUiso, hUpre⟩, hblow⟩ := h
  obtain ⟨g, hg⟩ := R.func W W' b
  have hP := (hg j).1
  haveI : Smooth b.f := b.smooth
  haveI : LocallyOfFiniteType W.structureMap := W.locally_of_finite_type
  haveI : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  have key := normalizedBlowup_smooth_base_change W.scheme W'.scheme N
    (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞) b.f hblow
  rw [FlatPullbacks.IdealSheaves.comap_ofIdeal_globalSections] at key
  let ν' : pullback (ν ≫ (R.T W).toBase j) b.f ⟶ (R.T W').stage j :=
    hP.lift (pullback.fst _ _ ≫ ν) (pullback.snd _ _)
      (by simp only [Category.assoc]; exact pullback.condition)
  have h1 : ν' ≫ (R.T W').toBase j = pullback.snd _ _ := hP.lift_snd _ _ _
  have h2 : ν' ≫ g j = pullback.fst _ _ ≫ ν := hP.lift_fst _ _ _
  have hL : IsPullback ν' (pullback.fst (ν ≫ (R.T W).toBase j) b.f) (g j) ν := by
    refine IsPullback.of_right ?_ h2 hP.flip
    rw [h1]
    exact (IsPullback.of_hasPullback _ _).flip
  haveI : Smooth (g j) := MorphismProperty.of_isPullback (P := @Smooth) hP.flip b.smooth
  haveI : Smooth (pullback.fst (ν ≫ (R.T W).toBase j) b.f) :=
    MorphismProperty.of_isPullback (P := @Smooth) hL (inferInstance : Smooth (g j))
  have hN' : Ingredients.IsNormalScheme (pullback (ν ≫ (R.T W).toBase j) b.f) := by
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := key
    exact hn
  refine ⟨_, ν', MorphismProperty.of_isPullback (P := @IsFinite) hL.flip hfin, hN',
    ⟨(g j) ⁻¹ᵁ U, ?_, ?_, ?_⟩, by rw [h1]; exact key⟩
  · exact hUd.preimage (g j).isOpenMap
  · have t := isPullback_morphismRestrict ν U
    have hc := (isPullback_morphismRestrict ν' ((g j) ⁻¹ᵁ U)).paste_vert hL
    let kk : (ν' ⁻¹ᵁ ((g j) ⁻¹ᵁ U) : Scheme) ⟶ (ν ⁻¹ᵁ U : Scheme) :=
      t.lift ((ν' ∣_ ((g j) ⁻¹ᵁ U)) ≫ ((g j) ∣_ U))
        ((ν' ⁻¹ᵁ ((g j) ⁻¹ᵁ U)).ι ≫ pullback.fst (ν ≫ (R.T W).toBase j) b.f)
        (by simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, h2])
    have hc' : IsPullback (ν' ∣_ ((g j) ⁻¹ᵁ U)) (kk ≫ (ν ⁻¹ᵁ U).ι) ((g j ∣_ U) ≫ U.ι) ν := by
      rw [t.lift_snd, morphismRestrict_ι]
      exact hc
    have top := IsPullback.of_bot hc' (t.lift_fst _ _ _).symm t
    exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) top.flip hUiso
  · have hs : ν' ⁻¹ᵁ ((g j) ⁻¹ᵁ U) = (pullback.fst (ν ≫ (R.T W).toBase j) b.f) ⁻¹ᵁ (ν ⁻¹ᵁ U) := by
      change (ν' ≫ g j) ⁻¹ᵁ U = (pullback.fst (ν ≫ (R.T W).toBase j) b.f ≫ ν) ⁻¹ᵁ U
      rw [h2]
    rw [hs]
    exact hUpre.preimage (Scheme.Hom.isOpenMap (pullback.fst (ν ≫ (R.T W).toBase j) b.f))

end Desingularization.FunctorialResolution
