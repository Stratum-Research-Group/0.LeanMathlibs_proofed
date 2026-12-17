import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.FibreDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.SmoothDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.RootTorsorStalks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable (p : ℕ) [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus (r0 : ℕ) : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)) :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerMap_eq_comp (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus p r0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_comp_algebraMap p r0).symm

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection_smooth : SmoothOfRelativeDimension 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection.{u} p) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusCoordinateRing_standardSmooth p))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus_isFinite (r0 : ℕ) (hr : 1 ≤ r0) : IsFinite (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus.{u} p r0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus, IsFinite.SpecMap_iff]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_finite p r0 hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsor_stalk_ringKrullDim_le_add_one (E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q' : Er'.EE ⟶ E'.EE)
    (t' : Er'.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (hup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E' Er' q' t') (y : Er'.EE) :
    ringKrullDim (Er'.EE.presheaf.stalk y) ≤ ringKrullDim (E'.EE.presheaf.stalk (q' y)) + 1 := by
  obtain ⟨hpb, -, -, -, -⟩ := hup
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  have := E'.lft
  have := Er'.lft
  have : IsLocallyNoetherian E'.EE := LocallyOfFiniteType.isLocallyNoetherian E'.s
  have : IsLocallyNoetherian Er'.EE := LocallyOfFiniteType.isLocallyNoetherian Er'.s
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus_isFinite p Er'.r0 Er'.r0_pos
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerMap_eq_comp] at hpb
  have hR : IsPullback (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p) :=
    IsPullback.of_hasPullback _ _
  have hL := IsPullback.of_right' hpb hR
  set h := hR.lift q' (t' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus p Er'.r0) (by rw [hpb.w, Category.assoc])
  have hlqf : LocallyQuasiFinite h :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hL.flip (inferInstance : LocallyQuasiFinite (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorToTorus p Er'.r0))
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsm : SmoothOfRelativeDimension 1 (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hR.flip (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection_smooth p)
  have : Smooth (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p))
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_locallyQuasiFinite h y
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_add_of_smooth (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p)) 1 (h y)
  have hq : pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusProjection p) (h y) = q' y := by
    rw [← Scheme.Hom.comp_apply, hR.lift_fst]
  rw [hq] at h2
  exact_mod_cast h1.trans h2

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.rootTorsor_stalk_ringKrullDim_le (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.RootTorsorDimensionBoundOfSmooth.{u} p := by
  intro E E' f n d _ hsm hd Er' q' t' hup y
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  have := E.lft
  have : IsLocallyNoetherian E.EE := LocallyOfFiniteType.isLocallyNoetherian E.s
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsor_stalk_ringKrullDim_le_add_one p E' Er' q' t' hup y
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_add_of_smooth f n (q' y)
  have h3 := hd (f (q' y))
  calc ringKrullDim (Er'.EE.presheaf.stalk y) ≤ ringKrullDim (E'.EE.presheaf.stalk (q' y)) + 1 := h1
    _ ≤ (ringKrullDim (E.EE.presheaf.stalk (f (q' y))) + n) + 1 := by gcongr
    _ ≤ (((d : ℕ) : WithBot ℕ∞) + n) + 1 := by gcongr
    _ = ((d + n + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.RootTorsorStalks
