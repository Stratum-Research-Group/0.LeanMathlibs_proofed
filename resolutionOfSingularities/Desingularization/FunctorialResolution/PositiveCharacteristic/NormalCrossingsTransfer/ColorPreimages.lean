import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.GermsAndGeneralizations
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.ColorPreimages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.support_localIdeal_eq_preimage_support {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (hξ : R.IsGenericUnresolvedPoint V ξ)
    (hJ : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ hξ).center) :
    ((J V ξ hξ).center.support : Set (R.localStage V ξ)) = R.localStageToStage V ξ ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  rw [← hJ, Scheme.IdealSheafData.support_comap]
  rfl

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.preimage_preimage_eq_of_comp {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) {ξ : V.variety.X} (hξ : R.IsGenericUnresolvedPoint V ξ)
    (φ : (J V ξ hξ).blowupScheme ⟶ Bl) (hφ : φ ≫ π = (J V ξ hξ).proj ≫ R.localStageToStage V ξ) (S : Set ((R.tower V).Y j)) :
    (J V ξ hξ).proj ⁻¹' (R.localStageToStage V ξ ⁻¹' S) = φ ⁻¹' (π ⁻¹' S) := by
  ext x
  simp only [Set.mem_preimage]
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hφ]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.isClosed_towerColor (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : ℕ) : IsClosed ((R.tower V).B j n) := by
  obtain ⟨_, _, _, hall⟩ := R.tower_admissible V
  exact (hall j).2.2.2.2.2.2.2.1 n

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_strictTransformColor_iff {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {Bl : Scheme.{u}} [NoetherianSpace Bl] (π : Bl ⟶ (R.tower V).Y j) {ξ : V.variety.X}
    (hξ : R.IsGenericUnresolvedPoint V ξ) (hJ : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ hξ).center)
    (φ : (J V ξ hξ).blowupScheme ⟶ Bl) (hφ : φ ≫ π = (J V ξ hξ).proj ≫ R.localStageToStage V ξ)
    (hst : ∀ t, IsIso (φ.stalkMap t)) (n : ℕ) (hn : ∀ m, n ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m) (x : (J V ξ hξ).blowupScheme) :
    x ∈ φ ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π n ↔ x ∈ R.localColors (J V ξ hξ) (Sum.inl n) := by
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform R J V π n hn]
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localColors, Sum.elim_inl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet, Set.mem_preimage]
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.support_localIdeal_eq_preimage_support R J hξ hJ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.preimage_preimage_eq_of_comp R J π hξ φ hφ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.preimage_preimage_eq_of_comp R J π hξ φ hφ, ← Set.preimage_sdiff]
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_closure_sdiff_iff_of_isIso_stalkMap φ hst ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.isClosed_towerColor R V n).preimage π.continuous)
    (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.preimage π.continuous).stableUnderSpecialization) x

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_preimage_exceptionalColor_iff (hOK : J.IsAdmissible) {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (hcl : IsClosed (R.unresolvedLocus V))
    (hJ : ∀ (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V)) {ξ : V.variety.X}
    (hξ : R.IsGenericUnresolvedPoint V ξ) (φ : (J V ξ hξ).blowupScheme ⟶ Bl) (hφ : φ ≫ π = (J V ξ hξ).proj ≫ R.localStageToStage V ξ)
    (hgen : ∀ t, (π ≫ (R.tower V).p j) (φ t) ⤳ ξ) (hemb : IsEmbedding φ) (m : ℕ) (x : (J V ξ hξ).blowupScheme) :
    x ∈ φ ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1)) ↔ x ∈ (J V ξ hξ).exceptional m := by
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional]
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor
  constructor
  · intro hx
    let A : {ξ' // R.IsGenericUnresolvedPoint V ξ'} → Set Bl := fun ξ' => {b | ∃ (e : (J V ξ'.1 ξ'.2).blowupScheme)
      (φ' : (J V ξ'.1 ξ'.2).blowupScheme ⟶ Bl), φ' ≫ π = (J V ξ'.1 ξ'.2).proj ≫ R.localStageToStage V ξ'.1 ∧
        e ∈ (J V ξ'.1 ξ'.2).exceptional m ∧ φ' e = b}
    have hsub : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColorImage R J V π m ⊆ ⋃ ξ', A ξ' := by
      rintro b ⟨ξ', h', e, φ', h1, h2, h3⟩
      exact Set.mem_iUnion.2 ⟨⟨ξ', h'⟩, e, φ', h1, h2, h3⟩
    have : Finite {ξ' // R.IsGenericUnresolvedPoint V ξ'} := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite R V hcl).to_subtype
    have hx2 : φ x ∈ ⋃ ξ', closure (A ξ') := by
      rw [← closure_iUnion_of_finite]
      exact closure_mono hsub hx
    obtain ⟨⟨ξ', h'⟩, hx3⟩ := Set.mem_iUnion.1 hx2
    have hover : A ⟨ξ', h'⟩ ⊆ (π ≫ (R.tower V).p j) ⁻¹' closure {ξ'} := by
      rintro b ⟨e, φ', h1, h2, rfl⟩
      apply subset_closure
      have hE : e ∈ (J V ξ' h').proj ⁻¹' ((J V ξ' h').center.support : Set _) := by
        rw [← (hOK V ξ' h').2.2.2.1]
        exact Set.mem_iUnion.2 ⟨m, h2⟩
      rw [(hOK V ξ' h').1] at hE
      have hE' : R.localStageToSpecStalk V ξ' ((J V ξ' h').proj e) = IsLocalRing.closedPoint _ := hE
      have hc : φ' ≫ π ≫ (R.tower V).p j = (J V ξ' h').proj ≫ R.localStageToSpecStalk V ξ' ≫ V.variety.X.fromSpecStalk ξ' := by
        rw [← Category.assoc, h1, Category.assoc]
        congr 1
        exact pullback.condition
      show (π ≫ (R.tower V).p j) (φ' e) = ξ'
      rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hE',
        Scheme.fromSpecStalk_closedPoint]
    have h4 : ξ' ⤳ (π ≫ (R.tower V).p j) (φ x) :=
      specializes_iff_mem_closure.2
        (closure_minimal hover (isClosed_closure.preimage (π ≫ (R.tower V).p j).continuous) hx3)
    have h5 : ξ' = ξ := hξ.2 ξ' h'.1 (h4.trans (hgen x))
    subst h5
    have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap ((J V ξ' hξ).proj ≫ R.localStageToStage V ξ')) := by
      rw [Scheme.IdealSheafData.comap_comp, hJ ξ' hξ]
      exact (J V ξ' hξ).isBlowup.1
    have hA : A ⟨ξ', h'⟩ ⊆ φ '' (J V ξ' hξ).exceptional m := by
      rintro b ⟨e, φ', h1, h2, rfl⟩
      have : φ' = φ := (hπ.2 _ _ hEC).unique h1 hφ
      exact ⟨e, h2, by rw [this]⟩
    have hx4 : φ x ∈ closure (φ '' (J V ξ' hξ).exceptional m) := closure_mono hA hx3
    have := hemb.closure_eq_preimage_closure_image ((J V ξ' hξ).exceptional m)
    rw [((hOK V ξ' hξ).2.1 m).closure_eq] at this
    rw [this]
    exact hx4
  · intro hx
    exact subset_closure ⟨ξ, hξ, x, φ, hφ, hx, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.not_mem_residualColor (hOK : J.IsAdmissible) {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {Bl : Scheme.{u}} [NoetherianSpace Bl] (π : Bl ⟶ (R.tower V).Y j)
    {ξ : V.variety.X} (hξ : R.IsGenericUnresolvedPoint V ξ) (hJ : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ hξ).center)
    (φ : (J V ξ hξ).blowupScheme ⟶ Bl) (hφ : φ ≫ π = (J V ξ hξ).proj ≫ R.localStageToStage V ξ)
    (hst : ∀ t, IsIso (φ.stalkMap t)) (x : (J V ξ hξ).blowupScheme) :
    φ x ∉ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor R J V π := by
  intro hx
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor at hx
  have hF : StableUnderSpecialization (⋃ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m) := fun a b hab ha => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨m, isClosed_closure.stableUnderSpecialization hab hm⟩
  obtain ⟨s', ⟨hs1, hs2⟩, hs3⟩ :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_specialization_of_mem_closure_sdiff ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.preimage π.continuous) hF hx
  have := hst x
  obtain ⟨t, -, rfl⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_generization_lift φ x s' hs3
  apply hs2
  have ht : t ∈ (J V ξ hξ).proj ⁻¹' ((J V ξ hξ).center.support : Set _) := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.support_localIdeal_eq_preimage_support R J hξ hJ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.preimage_preimage_eq_of_comp R J π hξ φ hφ]
    exact hs1
  rw [← (hOK V ξ hξ).2.2.2.1] at ht
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ht
  exact Set.mem_iUnion.2 ⟨m, subset_closure ⟨ξ, hξ, t, φ, hφ, hm, rfl⟩⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.ColorPreimages
