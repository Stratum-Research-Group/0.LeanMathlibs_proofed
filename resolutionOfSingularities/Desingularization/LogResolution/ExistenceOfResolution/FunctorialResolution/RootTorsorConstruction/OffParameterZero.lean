import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.LocalizedSmoothness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.OffParameterZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_of_openImmersion_smooth {X Y V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] (g : V ⟶ Y) [Smooth g] (v : V)
    (hY : IsRegularLocalRing (Y.presheaf.stalk (g v))) : IsRegularLocalRing (X.presheaf.stalk (j v)) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_stalk_of_mem_smoothLocus g v (by rw [g.smoothLocus_eq_top]; trivial) hY
  exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap v)).symm.commRingCatIsoToRingEquiv

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.ParamLocalization.{u} p)) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.ParamLocalization.{u} p)))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isOpenImmersion_paramLocalizationMap : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap.{u} (p := p)) :=
  IsOpenImmersion.of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap_comp_rootPowerMap (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap (p := p) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0 = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHomLocalized p r0)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_eq_spec, ← Spec.map_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHomLocalized]; rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.smooth_paramLocalizationMap_comp_rootPowerMap (r0 : ℕ) : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap (p := p) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap_comp_rootPowerMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.smooth_rootPowerHomLocalized p r0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.range_paramLocalizationMap : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap.{u} (p := p)).base =
    ((Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) : Set _) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, basicOpen_eq_of_affine]
  exact congrArg SetLike.coe (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.mem_range_paramLocalizationMap_of_not_mem {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {r0 : ℕ} (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0)
    (hx : x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).base x ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap (p := p)).base := by
  rw [Scheme.zeroLocus_singleton, Set.notMem_compl_iff] at hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.range_paramLocalizationMap]
  have h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) = (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) ⁻¹ᵁ
      (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) := (Scheme.preimage_basicOpen _ _).symm
  rw [h] at hx
  exact hx

variable (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullback : Scheme.{u} := pullback (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap.{u} (p := p))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullback E r0 ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0 := pullback.fst _ _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.smooth_paramLocalizedPullbackMap_comp : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0 ≫ pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) :=
  MorphismProperty.of_isPullback (P := @Smooth)
    ((IsPullback.of_hasPullback (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizationMap).flip.paste_vert
      (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.smooth_paramLocalizationMap_comp_rootPowerMap r0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_off_param_zero (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0) (hx : x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.stalk x) := by
  have hr : x ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0).base := by
    rw [Scheme.Pullback.range_fst]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.mem_range_paramLocalizationMap_of_not_mem x hx
  obtain ⟨d, rfl⟩ := hr
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_of_openImmersion_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0 ≫ pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) d (E.reg _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.not_mem_zeroLocus_param_of_rootParam (h1 : 1 ≤ r0) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0) (hx : x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).base x ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
  rw [Scheme.zeroLocus_singleton, Set.notMem_compl_iff] at hx ⊢
  have hpre : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).basicOpen ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).appTop E.T) =
      (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) ⁻¹ᵁ E.EE.basicOpen E.T := (Scheme.preimage_basicOpen _ _).symm
  have h2 : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).basicOpen ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).appTop E.T) := by
    have hu : IsUnit ((pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1)) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorUnit (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0))).isUnit
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pullback_param_eq_pow_mul_unitCoord, Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ (by omega), Scheme.basicOpen_of_isUnit _ hu]
    exact ⟨hx, trivial⟩
  rw [hpre] at h2
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_fiber_stalk_off_param_zero (h1 : 1 ≤ r0) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme)
    (hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι z ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z) := by
  set q := pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0) with hq
  set pF := (E.I.comapIso q).hom ≫ pullback.snd q E.I.subschemeι with hpF
  have hw : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι ≫ q = pF ≫ E.I.subschemeι := by
    rw [hpF, ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc, pullback.condition]
  have hF : IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι pF q E.I.subschemeι :=
    IsPullback.of_iso_pullback ⟨hw⟩ (E.I.comapIso q) (Scheme.IdealSheafData.comapIso_hom_fst _ _) (by rw [hpF])
  have hsq := (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).flip.paste_vert hF
  have : Smooth (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0) ≫ pF) :=
    MorphismProperty.of_isPullback (P := @Smooth) hsq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.smooth_paramLocalizedPullbackMap_comp E r0)
  have hr : z ∈ Set.range (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).base := by
    rw [Scheme.Pullback.range_fst]
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι z ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0).base
    rw [Scheme.Pullback.range_fst]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.mem_range_paramLocalizationMap_of_not_mem _ hz
  obtain ⟨d, rfl⟩ := hr
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_of_openImmersion_smooth _ (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0) ≫ pF) d (E.regOff _ ?_)
  have e := congrArg (fun k => k.base ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).base d)) hw
  change q.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.base ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).base d)) =
    E.I.subschemeι.base (pF.base ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).base d)) at e
  change E.I.subschemeι.base (pF.base ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramLocalizedPullbackMap E r0)).base d)) ∉ _
  rw [← e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.not_mem_zeroLocus_param_of_rootParam E r0 h1 _ hz

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.OffParameterZero
