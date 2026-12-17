import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.StageMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.ClosureDifferences
import Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.StalkBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.AdmissibleAscent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.admissible_ascends (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R := by
  intro X Y b y ξ hb hy hξ DX DY hcomp hok
  subst hb
  obtain ⟨hJ, hE⟩ := hcomp
  change DX.center.comap (R.localStageMap b y) = DY.center at hJ
  obtain ⟨hsupp, hcl, hfin, hunion, hgood⟩ := hok
  have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMapOfEq b y (b.morphism y) rfl)) := by
    rw [R.localIdeal_comap_comp]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((DX.center.comap (R.localStageMap b y)).comap DY.proj)
    rw [hJ]
    exact DY.isBlowup.1
  have hEm : ∀ m, DY.exceptional m = DX.lift _ hc ⁻¹' DX.exceptional m := fun m => (hE hc m).symm
  set L := DX.lift _ hc with hLdef
  have hLπ : L ≫ DX.proj = DY.proj ≫ R.localStageMap b y := DX.lift_proj _ hc
  have := R.flat_localMap b y
  have hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd DX.proj (R.localStageMap b y)) DY.center := by
    rw [← hJ]
    exact _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat _ _ _ DX.proj DX.center (R.localStageMap b y) DX.isBlowup
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso DY.isBlowup hQ
  have hL : L = e.hom ≫ pullback.fst DX.proj (R.localStageMap b y) := by
    symm
    apply DX.lift_unique
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
    rfl
  have sqQ := (IsPullback.of_hasPullback DX.proj (R.localStageMap b y)).paste_vert (R.localMap_isPullback b y)
  have sqL : IsPullback L (DY.proj ≫ R.localStageToSpecStalk Y y) (DX.proj ≫ R.localStageToSpecStalk X (b.morphism y))
      (Spec.map (b.morphism.stalkMap y)) := by
    rw [hL]
    have s0 : IsPullback e.hom (DY.proj ≫ R.localStageToSpecStalk Y y)
        (pullback.snd DX.proj (R.localStageMap b y) ≫ R.localStageToSpecStalk Y y) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← Category.assoc, he]⟩
    have h := s0.paste_horiz sqQ
    rwa [Category.id_comp] at h
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNoetherian_datumBlowup R DX
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNoetherian_datumBlowup R DY
  have := b.smooth
  have hfl : Flat L := by
    have : Flat (pullback.fst DX.proj (R.localStageMap b y)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
        (IsPullback.of_hasPullback DX.proj (R.localStageMap b y)).flip ‹_›
    rw [hL]
    infer_instance
  have hgen : GeneralizingMap L := Flat.generalizingMap L
  have hC : L ⁻¹' (DX.proj ⁻¹' (DX.center.support : Set (R.localStage X (b.morphism y)))) =
      DY.proj ⁻¹' (DY.center.support : Set (R.localStage Y y)) := by
    ext z
    rw [← hJ]
    simp only [Set.mem_preimage, Scheme.IdealSheafData.support_comap]
    rw [← Scheme.Hom.comp_apply, hLπ, Scheme.Hom.comp_apply]
    rfl
  have hlt : R.localStageMap b y ≫ R.localStageToStage X (b.morphism y) = R.localStageToStage Y y ≫ R.stageMap b j := pullback.lift_fst _ _ _
  have hF : ∀ n, L ⁻¹' (DX.proj ⁻¹' (R.localStageToStage X (b.morphism y) ⁻¹' (R.tower X).B j n)) =
      DY.proj ⁻¹' (R.localStageToStage Y y ⁻¹' (R.tower Y).B j n) := by
    intro n
    ext z
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.colors_eq_preimage_map R b j n]
    simp only [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, hLπ, Category.assoc, hlt,
      ← Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hcol : R.localColors DY = fun n => L ⁻¹' R.localColors DX n := by
    funext n
    cases n with
    | inr m => exact hEm m
    | inl n =>
      simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localColors, Sum.elim_inl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet]
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.preimage_closure_sdiff L L.continuous hgen
        ((((R.tower_admissible X).choose_spec.2.2 j).2.2.2.2.2.2.2.1 n).preimage (R.localStageToStage X (b.morphism y)).continuous
          |>.preimage DX.proj.continuous) (DX.center.support.isClosed.preimage DX.proj.continuous), hF n, hC]
  have hI : Y.ideal.comap (DY.proj ≫ R.localStageToStage Y y ≫ (R.tower Y).p j) =
      (X.ideal.comap (DX.proj ≫ R.localStageToStage X (b.morphism y) ≫ (R.tower X).p j)).comap L := by
    rw [← Scheme.IdealSheafData.comap_comp, b.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
    congr 1
    rw [reassoc_of% hLπ, reassoc_of% hlt, R.map_comp_projection]
    simp only [Category.assoc]
  refine ⟨?_, fun m => hEm m ▸ (hcl m).preimage L.continuous, hfin.subset ?_, ?_, ?_⟩
  · rw [← hJ]
    ext z
    rw [Scheme.IdealSheafData.support_comap]
    change R.localStageMap b y z ∈ (DX.center.support : Set _) ↔ R.localStageToSpecStalk Y y z = closedPoint _
    rw [hsupp]
    change R.localStageToSpecStalk X (b.morphism y) (R.localStageMap b y z) = closedPoint _ ↔ _
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.localToSpec_localMap R b y, Scheme.Hom.comp_apply]
    constructor
    · exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.closed_fiber_point R hGS b y hy hξ _
    · intro h
      rw [h]
      exact comap_closedPoint (b.morphism.stalkMap y).hom
  · rintro m ⟨z, hz⟩
    rw [hEm] at hz
    exact ⟨L z, hz⟩
  · simp_rw [hEm, ← Set.preimage_iUnion, hunion]
    exact hC
  · intro z
    rw [hcol, hI]
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.isNormalCrossingsAt_stalk_baseChange_iff hGS hGL b.morphism y _ L _ sqL z _ _).mpr (hgood (L z))

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.admissible_ascends_of_invariance (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodAscends.{u} :=
  fun _ _ _ _ _ _ _ _ R => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.admissible_ascends R hGS hGL

end

end Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.AdmissibleAscent
