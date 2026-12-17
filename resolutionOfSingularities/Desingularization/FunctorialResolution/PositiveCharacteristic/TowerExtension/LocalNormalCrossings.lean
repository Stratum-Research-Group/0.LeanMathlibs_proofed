import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.GlobalCenterLocalizes
import Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.NormalCrossingsStalkIso
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.ColorPreimages
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.GermsAndGeneralizations
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.LocalNormalCrossings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.local_normal_crossings : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NormalCrossingsOverGenericPoints.{u} := by
  intro k _ _ p _ _ s j R J hCan hOK V Bl π hπ ξ hξ b hb
  have hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u} := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage_of_isOpen_normalCrossingsLocus _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isOpen_normalCrossingsLocus
  have hcl : IsClosed (R.unresolvedLocus V) := hSC k p s j R V
  have hJ : ∀ (ξ' : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ'), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ') = (J V ξ' h).center :=
    fun ξ' h => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenterLocalizes_of_singularImage_closed hSC k p s j R J hCan hOK V ξ' h
  have hflat : Flat (R.localStageToStage V ξ) := by
    exact MorphismProperty.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)).flip (_root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.flat_fromSpecStalk _ _)
  have hb' := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat _ _ _ π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) (R.localStageToStage V ξ) hπ
  rw [hJ ξ hξ] at hb'
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso
    ((J V ξ hξ).isBlowup : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (J V ξ hξ).proj (J V ξ hξ).center) hb'
  let φ : (J V ξ hξ).blowupScheme ⟶ Bl := e.hom ≫ pullback.fst π (R.localStageToStage V ξ)
  have hφ : φ ≫ π = (J V ξ hξ).proj ≫ R.localStageToStage V ξ := by
    simp only [φ]
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have hPB : IsPullback φ (J V ξ hξ).proj π (R.localStageToStage V ξ) := IsPullback.of_iso_pullback ⟨hφ⟩ e rfl he
  have hL : IsPullback (R.localStageToStage V ξ) (R.localStageToSpecStalk V ξ) ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ) :=
    IsPullback.of_hasPullback _ _
  have hBig := hPB.paste_vert hL
  have hst : ∀ t, IsIso (φ.stalkMap t) := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isIso_stalkMap_of_isPullback_specStalk ξ _ φ _ hBig
  have hgen : ∀ t, (π ≫ (R.tower V).p j) (φ t) ⤳ ξ := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.specializes_of_isPullback_specStalk ξ _ φ _ hBig
  have hemb : IsEmbedding φ := by
    have : IsPreimmersion φ := by
      rw [← hBig.isoPullback_hom_fst]
      infer_instance
    exact IsPreimmersion.isEmbedding φ
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π ≫ (R.tower V).p j)
    (g := V.variety.X.fromSpecStalk ξ) b (IsLocalRing.closedPoint _)
    (by rw [Scheme.fromSpecStalk_closedPoint, Scheme.Hom.comp_apply, hb])
  let x0 := hBig.isoPullback.inv z
  have hbz : φ x0 = b := by
    simp only [x0]
    rw [← Scheme.Hom.comp_apply, hBig.isoPullback_inv_fst, hz]
  have : IsLocallyNoetherian ((R.tower V).Y j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R V j
  have : LocallyOfFiniteType π := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπ
  have : IsLocallyNoetherian Bl := LocallyOfFiniteType.isLocallyNoetherian π
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
  have : IsProper ((R.tower V).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R V j
  have : CompactSpace ((R.tower V).Y j) := QuasiCompact.compactSpace_of_compactSpace ((R.tower V).p j)
  have : QuasiCompact π := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf hπ
  have : CompactSpace Bl := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian Bl := {}
  have : NoetherianSpace Bl := inferInstance
  have : LocallyOfFiniteType (R.localStageToSpecStalk V ξ) := by
    exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hL inferInstance
  have : IsLocallyNoetherian (R.localStage V ξ) := LocallyOfFiniteType.isLocallyNoetherian (R.localStageToSpecStalk V ξ)
  have : LocallyOfFiniteType (J V ξ hξ).proj := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (J V ξ hξ).isBlowup
  have : IsLocallyNoetherian (J V ξ hξ).blowupScheme := LocallyOfFiniteType.isLocallyNoetherian (J V ξ hξ).proj
  rw [← hbz]
  refine (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.normalCrossings_iff_of_isIso_stalkMap Bl (J V ξ hξ).blowupScheme φ x0 (hst x0) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π) _).1 ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, hφ, Category.assoc]
  have hgood := (hOK V ξ hξ).2.2.2.2 x0
  have hemp : ∀ m, R.localColors (J V ξ hξ) (Sum.inl (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m)) = ∅ := by
    intro m
    have h0 : (R.tower V).B j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m) = ∅ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.colors_exceptionalIndex_eq_empty (R.tower_admissible V) j j m le_rfl
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localColors, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet, h0]
  have hcloc : ∀ i, IsClosed (R.localColors (J V ξ hξ) i) := by
    intro i
    cases i with
    | inl n => exact isClosed_closure
    | inr m => exact (hOK V ξ hξ).2.1 m
  let fidx : ℕ ⊕ ℕ → ℕ := Sum.elim id (fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1))
  have hgerm : ∀ i, x0 ∈ R.localColors (J V ξ hξ) i → ∀ x',
      x' ∈ φ ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (fidx i) ↔ x' ∈ R.localColors (J V ξ hξ) i := by
    intro i hi x'
    cases i with
    | inl n =>
      have hn : ∀ m, n ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m := by
        rintro m rfl
        rw [hemp m] at hi
        exact hi
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_strictTransformColor_iff R J π hξ (hJ ξ hξ) φ hφ hst n hn x'
    | inr m => exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_exceptionalColor_iff R J hOK hcl hJ π hπ hξ φ hφ hgen hemb m x'
  refine _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.isNormalCrossingsAt_of_bijective_germ (R.localColors (J V ξ hξ)) (fun n => φ ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π n) _ x0 hcloc
    (fun i => ⟨fidx i.1, (hgerm i.1 i.2 x0).2 i.2⟩) ⟨?_, ?_⟩ (fun i x' _ => hgerm i.1 i.2 x') hgood
  · rintro ⟨i1, h1⟩ ⟨i2, h2⟩ h
    have h' : fidx i1 = fidx i2 := congrArg Subtype.val h
    apply Subtype.ext
    cases i1 with
    | inl a =>
      cases i2 with
      | inl b => exact congrArg Sum.inl h'
      | inr m =>
        exfalso
        have : a = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1) := h'
        subst this
        rw [hemp] at h1
        exact h1
    | inr m =>
      cases i2 with
      | inl b =>
        exfalso
        have : b = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1) := h'.symm
        subst this
        rw [hemp] at h2
        exact h2
      | inr m' =>
        have h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m' + 1) := h'
        unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex at h3
        have h4 : Nat.pair j (m + 1) = Nat.pair j (m' + 1) := by omega
        have h5 := (Nat.pair_eq_pair.1 h4).2
        have : m = m' := by omega
        exact congrArg Sum.inr this
  · rintro ⟨n, hn⟩
    by_cases hex : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m
    · obtain ⟨m, rfl⟩ := hex
      cases m with
      | zero =>
        exfalso
        have : φ x0 ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor R J V π := by
          have := hn
          simp only [Set.mem_preimage, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual] at this
          exact this
        exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.not_mem_residualColor R J hOK π hξ (hJ ξ hξ) φ hφ hst x0 this
      | succ m =>
        have hx : x0 ∈ (J V ξ hξ).exceptional m :=
          (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_exceptionalColor_iff R J hOK hcl hJ π hπ hξ φ hφ hgen hemb m x0).1 hn
        exact ⟨⟨Sum.inr m, hx⟩, rfl⟩
    · push Not at hex
      have hx : x0 ∈ R.localColors (J V ξ hξ) (Sum.inl n) :=
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_strictTransformColor_iff R J π hξ (hJ ξ hξ) φ hφ hst n (fun m h => hex m h) x0).1 hn
      exact ⟨⟨Sum.inl n, hx⟩, rfl⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.LocalNormalCrossings
