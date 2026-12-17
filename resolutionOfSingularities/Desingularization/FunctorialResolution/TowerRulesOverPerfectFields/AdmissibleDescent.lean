import Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.FlatPreimageClosure
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.RegularityAlongSmooth.AscentAndDescent
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.AdmissibleDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.admissible_descends (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodDescendsAt R := by
  intro X Y b y ξ hb hy hξ DX DY hC hok
  subst hb
  obtain ⟨hJ, hE0⟩ := hC
  have hflat : Flat (R.localStageMapOfEq b y (b.morphism y) rfl) := R.flat_localMapAt b y _ rfl
  have hsurjβ : Surjective (R.localStageMapOfEq b y (b.morphism y) rfl) := R.surjective_localMapAt b y _ rfl
  have haff : IsAffineHom (R.localStageMapOfEq b y (b.morphism y) rfl) := R.isAffineHom_localMapAt b y _ rfl
  have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMapOfEq b y (b.morphism y) rfl)) := by
    rw [Scheme.IdealSheafData.comap_comp, hJ]; exact DY.isBlowup.1
  let l := DX.lift (DY.proj ≫ R.localStageMapOfEq b y (b.morphism y) rfl) hc
  have hl : l ≫ DX.proj = DY.proj ≫ R.localStageMapOfEq b y (b.morphism y) rfl := DX.lift_proj _ hc
  have hE : ∀ m, l ⁻¹' DX.exceptional m = DY.exceptional m := hE0 hc
  have hls : Function.Surjective l := _root_.Desingularization.FunctorialResolution.SmoothDescent.blowup_lift_surjective R X Y b y _ rfl hy hξ DX DY hJ hc
  have hYbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong DY.proj (DX.center.comap (R.localStageMapOfEq b y (b.morphism y) rfl)) := hJ ▸ DY.isBlowup
  have hsq : IsPullback l DY.proj DX.proj (R.localStageMapOfEq b y (b.morphism y) rfl) :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.isPullback_blowup_lift_of_flat _ DX.center DX.proj DX.isBlowup DY.proj hYbl l hl
  have hlflat : Flat l := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hsq.flip hflat
  have hlqc : QuasiCompact l :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact) hsq.flip inferInstance
  have hlsurj : Surjective l := ⟨hls⟩
  have hcomm_spec : R.localStageMapOfEq b y (b.morphism y) rfl ≫ R.localStageToSpecStalk X (b.morphism y) =
      R.localStageToSpecStalk Y y ≫ Spec.map (b.morphism.stalkMap y) := pullback.lift_snd _ _ _
  have hcomm_Y : R.localStageMapOfEq b y (b.morphism y) rfl ≫ R.localStageToStage X (b.morphism y) = R.localStageToStage Y y ≫ R.stageMap b j :=
    pullback.lift_fst _ _ _
  have hsuppJ : (DY.center.support : Set (R.localStage Y y)) = R.localStageMapOfEq b y (b.morphism y) rfl ⁻¹' DX.center.support := by
    rw [← hJ, Scheme.IdealSheafData.support_comap]; rfl
  have hpre : ∀ T : Set (R.localStage X (b.morphism y)),
      DY.proj ⁻¹' (R.localStageMapOfEq b y (b.morphism y) rfl ⁻¹' T) = l ⁻¹' (DX.proj ⁻¹' T) := by
    intro T; ext z; simp only [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hl]
  have h1 : (DX.center.support : Set (R.localStage X (b.morphism y))) =
      R.localStageToSpecStalk X (b.morphism y) ⁻¹' {IsLocalRing.closedPoint (X.variety.X.presheaf.stalk (b.morphism y))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := hsurjβ.surj x
      have hz : z ∈ (DY.center.support : Set (R.localStage Y y)) := by rw [hsuppJ]; exact hx
      rw [hok.1] at hz
      have hz' : R.localStageToSpecStalk Y y z = IsLocalRing.closedPoint _ := hz
      show R.localStageToSpecStalk X (b.morphism y) (R.localStageMapOfEq b y (b.morphism y) rfl z) = _
      rw [← Scheme.Hom.comp_apply, hcomm_spec, Scheme.Hom.comp_apply, hz']
      exact IsLocalRing.comap_closedPoint (b.morphism.stalkMap y).hom
    · intro hx
      have hx' : R.localStageToSpecStalk X (b.morphism y) x = IsLocalRing.closedPoint _ := hx
      have hsq1 : IsPullback (R.localStageMap b y) (R.localStageToSpecStalk Y y) (R.localStageToSpecStalk X (b.morphism y)) (Spec.map (b.morphism.stalkMap y)) :=
        R.localMap_isPullback b y
      obtain ⟨z', h1', h2'⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := R.localStageToSpecStalk X (b.morphism y)) (g := Spec.map (b.morphism.stalkMap y)) x
        (IsLocalRing.closedPoint (Y.variety.X.presheaf.stalk y))
        (hx'.trans (IsLocalRing.comap_closedPoint (b.morphism.stalkMap y).hom).symm)
      have hz1 : R.localStageMap b y (hsq1.isoPullback.inv z') = x := by
        rw [← Scheme.Hom.comp_apply hsq1.isoPullback.inv (R.localStageMap b y) z', hsq1.isoPullback_inv_fst]; exact h1'
      have hz2 : R.localStageToSpecStalk Y y (hsq1.isoPullback.inv z') = IsLocalRing.closedPoint _ := by
        rw [← Scheme.Hom.comp_apply hsq1.isoPullback.inv (R.localStageToSpecStalk Y y) z', hsq1.isoPullback_inv_snd]; exact h2'
      have hzs : hsq1.isoPullback.inv z' ∈ (DY.center.support : Set (R.localStage Y y)) := by rw [hok.1]; exact hz2
      rw [hsuppJ] at hzs
      rw [← hz1]; exact hzs
  have hEc : ∀ m, IsClosed (DX.exceptional m) := fun m =>
    (Flat.isQuotientMap_of_surjective l).isClosed_preimage.mp (by rw [hE m]; exact hok.2.1 m)
  have hfin : {m | (DX.exceptional m).Nonempty}.Finite := by
    have : {m | (DX.exceptional m).Nonempty} = {m | (DY.exceptional m).Nonempty} := by
      ext m; simp only [Set.mem_ofPred_eq]; rw [← hE m, hls.nonempty_preimage]
    rw [this]; exact hok.2.2.1
  have hU : (⋃ m, DX.exceptional m) = DX.proj ⁻¹' (DX.center.support : Set (R.localStage X (b.morphism y))) := by
    apply hls.preimage_injective
    rw [Set.preimage_iUnion]
    simp only [hE]
    rw [hok.2.2.2.1, hsuppJ, hpre]
  have hXn : IsNoetherian (R.localStage X (b.morphism y)) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R X (b.morphism y)).1
  have hYn : IsNoetherian (R.localStage Y y) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R Y y).1
  have : LocallyOfFiniteType DX.proj := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf DX.isBlowup
  have : QuasiCompact DX.proj := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf DX.isBlowup
  have : LocallyOfFiniteType DY.proj := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf DY.isBlowup
  have : IsLocallyNoetherian DX.blowupScheme := LocallyOfFiniteType.isLocallyNoetherian DX.proj
  have : IsLocallyNoetherian DY.blowupScheme := LocallyOfFiniteType.isLocallyNoetherian DY.proj
  have : CompactSpace DX.blowupScheme := QuasiCompact.compactSpace_of_compactSpace DX.proj
  have : IsNoetherian DX.blowupScheme := {}
  have hmapB : ∀ n, (R.tower Y).B j n = R.stageMap b j ⁻¹' (R.tower X).B j n := fun n =>
    (Classical.choose_spec (R.tower_pullback X Y b) j).2.2.2.2 n
  obtain ⟨_, _, _, hokX⟩ := R.tower_admissible X
  have hBc : ∀ n, IsClosed ((R.tower X).B j n) := (hokX j).2.2.2.2.2.2.2.1
  have hcol : R.localColors DY = fun n => l ⁻¹' R.localColors DX n := by
    funext n
    rcases n with n | m
    · show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet DY.proj _ _ = l ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet DX.proj _ _
      unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
      have hB : R.localStageToStage Y y ⁻¹' (R.tower Y).B j n =
          R.localStageMapOfEq b y (b.morphism y) rfl ⁻¹' (R.localStageToStage X (b.morphism y) ⁻¹' (R.tower X).B j n) := by
        rw [hmapB n]; ext z; simp only [Set.mem_preimage]
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomm_Y]
      have hF : IsClosed (DX.proj ⁻¹' (R.localStageToStage X (b.morphism y) ⁻¹' (R.tower X).B j n)) :=
        ((hBc n).preimage (R.localStageToStage X (b.morphism y)).continuous).preimage DX.proj.continuous
      have hO : IsOpen (DX.proj ⁻¹' (DX.center.support : Set (R.localStage X (b.morphism y))))ᶜ :=
        (DX.center.support.isClosed.preimage DX.proj.continuous).isOpen_compl
      rw [hB, hsuppJ, hpre, hpre, ← Set.preimage_sdiff, Set.sdiff_eq]
      exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.preimage_closure_inter_open l hF hO).symm
    · exact (hE m).symm
  have hI : Y.ideal.comap (DY.proj ≫ R.localStageToStage Y y ≫ (R.tower Y).p j) =
      (X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)).comap l := by
    have key : DY.proj ≫ R.localStageToStage Y y ≫ R.stageMap b j = l ≫ DX.proj ≫ R.localStageToStage X (b.morphism y) := by
      rw [← hcomm_Y, ← Category.assoc, ← hl, Category.assoc]
    have e : (DY.proj ≫ R.localStageToStage Y y ≫ (R.tower Y).p j) ≫ b.morphism = l ≫ DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j := by
      simp only [Category.assoc]
      rw [← R.map_comp_projection b j, ← Category.assoc (R.localStageToStage Y y) (R.stageMap b j), ← Category.assoc DY.proj, key]
      simp only [Category.assoc]
    rw [b.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e]
  have hsq2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.isPullback_comp_mono (hsq.paste_vert (R.localMap_isPullback b y))
    (X.variety.X.fromSpecStalk (b.morphism y))
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk] at hsq2
  let pX : DX.blowupScheme ⟶ X.variety.X := (DX.proj ≫ R.localStageToSpecStalk X (b.morphism y)) ≫ X.variety.X.fromSpecStalk (b.morphism y)
  let h : pullback pX b.morphism ⟶ DX.blowupScheme := pullback.fst pX b.morphism
  have hsm : Smooth h :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback pX b.morphism).flip
      b.smooth
  let g : DY.blowupScheme ⟶ pullback pX b.morphism :=
    pullback.lift l ((DY.proj ≫ R.localStageToSpecStalk Y y) ≫ Y.variety.X.fromSpecStalk y) (hsq2.w.trans (Category.assoc _ _ _).symm)
  have hgh : g ≫ h = l := pullback.lift_fst _ _ _
  have hsq4 : IsPullback (g ≫ h) (DY.proj ≫ R.localStageToSpecStalk Y y) pX (Y.variety.X.fromSpecStalk y ≫ b.morphism) := by
    rw [hgh]; exact hsq2
  have hleft : IsPullback g (DY.proj ≫ R.localStageToSpecStalk Y y) (pullback.snd pX b.morphism) (Y.variety.X.fromSpecStalk y) :=
    IsPullback.of_right hsq4 (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback pX b.morphism)
  have hiso : ∀ x', IsIso (g.stalkMap x') := by
    intro x'
    have e : hleft.isoPullback.hom ≫ pullback.fst _ _ = g := hleft.isoPullback_hom_fst
    have h1 : IsIso ((pullback.fst (pullback.snd pX b.morphism) (Y.variety.X.fromSpecStalk y)).stalkMap
        (hleft.isoPullback.hom x')) :=
      _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.localization_stalk_iso Y.variety.X (pullback pX b.morphism) (pullback.snd pX b.morphism) y (hleft.isoPullback.hom x')
    have h2 := ((isIso_iff_isIso_stalkMap hleft.isoPullback.hom).mp inferInstance).2 x'
    rw [← e, Scheme.Hom.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have : IsLocallyNoetherian (pullback pX b.morphism) := LocallyOfFiniteType.isLocallyNoetherian h
  have hgood : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt DX.blowupScheme (R.localColors DX) (X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)) x := by
    intro x
    obtain ⟨x', rfl⟩ := hls x
    have H0 := hok.2.2.2.2 x'
    rw [hI, hcol] at H0
    have ecol : (fun n => g ⁻¹' (h ⁻¹' R.localColors DX n)) = fun n => l ⁻¹' R.localColors DX n := by
      rw [← hgh]; rfl
    have eI : ((X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)).comap h).comap g =
        (X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)).comap l := by
      rw [← Scheme.IdealSheafData.comap_comp, hgh]
    have H1 := (hGL _ _ g x' (hiso x') (fun n => h ⁻¹' R.localColors DX n)
      ((X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)).comap h)).mp (by rw [ecol, eI]; exact H0)
    have H2 := (hGS _ _ h hsm (R.localColors DX) _ (g x')).mp H1
    have hx : h (g x') = l x' := by rw [← Scheme.Hom.comp_apply, hgh]
    rw [hx] at H2
    exact H2
  exact ⟨h1, hEc, hfin, hU, hgood⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.admissible_descends_of_invariance (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodDescends.{u} :=
  fun _ _ _ _ _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.admissible_descends R hGS hGL

end

end

end Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.AdmissibleDescent
