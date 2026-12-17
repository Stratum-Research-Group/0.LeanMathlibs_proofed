import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.NormalizedTower.ExistenceOfNormalizedBlowups
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isBlowup_of_isBlowupAlong {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) :
    _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I := h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.support_first_ideal_eq_nonNormalCrossingsLocus (hj : 0 < j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    (((R.tower W).c 0).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).inv).support = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible W
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe]
  constructor
  · intro hx
    have := (h 0).1 hx
    rwa [Set.mem_preimage, show (R.tower W).p 0 = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).hom from rfl, _root_.Desingularization.FunctorialResolution.NormalizedTower.iso_hom_inv_apply] at this
  · intro hx
    obtain ⟨y, hy, rfl⟩ := R.nonNormalCrossingsLocus_subset_image_center W hj hx
    rw [show (R.tower W).p 0 = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).hom from rfl, _root_.Desingularization.FunctorialResolution.NormalizedTower.iso_inv_hom_apply]
    exact hy

include R in
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNowhereDense_nonNormalCrossingsLocus (hj : 0 < j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsNowhereDense (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible W
  rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.support_first_ideal_eq_nonNormalCrossingsLocus R hj W, Scheme.IdealSheafData.support_comap]
  exact _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).inv ⊤ (by simp)
    ((R.tower W).c 0).support.isClosed (h 0).2.1

include R in
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isClosed_nonNormalCrossingsLocus (hj : 0 < j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W) := by
  rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.support_first_ideal_eq_nonNormalCrossingsLocus R hj W]; exact TopologicalSpace.Closeds.isClosed _

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.dense_of_dense_preimage (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (G : W.variety.X.Opens)
    (hG : Dense (((R.tower W).p 0 ⁻¹ᵁ G : ((R.tower W).Y 0).Opens) : Set ((R.tower W).Y 0))) : Dense (G : Set W.variety.X) := by
  have hs : Function.Surjective ((R.tower W).p 0).base := fun x =>
    ⟨(_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).inv x, by rw [show (R.tower W).p 0 = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).hom from rfl, _root_.Desingularization.FunctorialResolution.NormalizedTower.iso_hom_inv_apply]⟩
  have h := hs.denseRange.dense_image ((R.tower W).p 0).continuous hG
  rwa [Scheme.Hom.coe_preimage, Set.image_preimage_eq _ hs] at h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.projection_surjective (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : ℕ) : Function.Surjective ((R.tower W).p n).base := by
  obtain ⟨G, _, _, h⟩ := R.tower_admissible W
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R W n
  have hiso : IsIso ((R.tower W).p n ∣_ G) := (h n).2.2.2.2.2.2.1
  have hRd : Dense (G : Set W.variety.X) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.dense_of_dense_preimage R W G (h 0).2.2.2.2.2.1
  have hcl : IsClosed (Set.range ((R.tower W).p n).base) := ((R.tower W).p n).isClosedMap.isClosed_range
  have hsub : (G : Set W.variety.X) ⊆ Set.range ((R.tower W).p n).base := fun y hy => by
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.FunctorialResolution.Composition.exists_preimage_of_isIso_restrict ((R.tower W).p n) G hy
    exact ⟨x, hx⟩
  intro y
  exact closure_minimal hsub hcl (hRd.closure_eq ▸ Set.mem_univ y)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stalk_isDomain_isIntegrallyClosed (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (x : W.variety.X) :
    IsDomain (W.variety.X.presheaf.stalk x) ∧ IsIntegrallyClosed (W.variety.X.presheaf.stalk x) := by
  obtain ⟨hreg, -⟩ := W.admissible.2.1 x
  exact ⟨_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩

variable [PerfectField k] (hNE : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizationExists.{u})

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_isNormalizedBlowup_stage (hNB : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupComp.{u}) (hBE : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupExists.{u}) (hNU : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizationUnique.{u}) (hNBl : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupOfNormalization.{u})
    (hj : 0 < j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : ∀ m : ℕ, ∃ d : ℕ → ℕ,
      _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W (m + 1) ≫ (R.tower W).p (m + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d (m + 1)) ∧
      ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d (m + 1)).support : Set W.variety.X) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W
  | 0 => by
      refine ⟨fun _ => 1, ?_, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.support_first_ideal_eq_nonNormalCrossingsLocus R hj W⟩
      have hb : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong ((R.tower W).π 0 ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).hom)
          (((R.tower W).c 0).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).inv) := by
        refine _root_.Desingularization.FunctorialResolution.isBlowup_comp_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W) ?_
        rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
        exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isBlowup_of_isBlowupAlong ((R.tower W).blowup 0)
      have h := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_of_isNormalization hb (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W 1)
      rwa [show (R.tower W).π 0 ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W).hom = (R.tower W).p 1 from (R.tower W).π_p 0] at h
  | m + 1 => by
      obtain ⟨d, hN, hS⟩ := exists_isNormalizedBlowup_stage hNB hBE hNU hNBl hj W m
      obtain ⟨_, _, _, hok⟩ := R.tower_admissible W
      set n := m + 1 with hn
      obtain ⟨hfin, hnor, U, hUd, hUi, hUp⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W n
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R W n
      have := W.variety.lft
      have := W.variety.qc
      have := W.variety.reduced
      have : IsNoetherian W.variety.X := by
        have : IsLocallyNoetherian W.variety.X := LocallyOfFiniteType.isLocallyNoetherian W.variety.s
        have : CompactSpace W.variety.X := QuasiCompact.compactSpace_of_compactSpace W.variety.s
        exact {}
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R W n
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R W n
      have hred : IsReduced (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE W n) := _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hnor
      set π₁ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W n ≫ (R.tower W).p n with hπ₁
      set J := ((R.tower W).c n).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W n) with hJ
      have hJnd : IsNowhereDense (J.support : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE W n)) := by
        rw [hJ, Scheme.IdealSheafData.support_comap]
        exact _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict _ U hUp ((R.tower W).c n).support.isClosed (hok n).2.1
      obtain ⟨W₂, π₂, hπ₂⟩ :=
        hBE k _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W n ≫ (R.tower W).p n ≫ W.variety.s) hred inferInstance inferInstance J hJnd
      have hInd : IsNowhereDense ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n).support : Set W.variety.X) := by
        rw [hS]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNowhereDense_nonNormalCrossingsLocus R hj W
      have hnorm : ∀ x : W.variety.X, x ∉ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n).support →
          IsDomain (W.variety.X.presheaf.stalk x) ∧ IsIntegrallyClosed (W.variety.X.presheaf.stalk x) :=
        fun x _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stalk_isDomain_isIntegrallyClosed W x
      have hsupp : (J.support : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE W n)) ⊆ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n).comap π₁).support := by
        intro x hx
        rw [hJ, Scheme.IdealSheafData.support_comap] at hx
        rw [Scheme.IdealSheafData.support_comap]
        show π₁ x ∈ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n).support : Set W.variety.X)
        rw [hS, hπ₁, Scheme.Hom.comp_apply]
        exact (hok n).1 hx
      obtain ⟨d₀, hd₀⟩ := hNB W.variety.X _ W₂ π₁ π₂ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n) J hInd hJnd hnorm hsupp hN hπ₂
      let d' := Function.update d n (max d₀ 1)
      have hcg : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d' n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n :=
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_congr R hNE W n (fun m' hm' => Function.update_of_ne (by omega) _ _)
      have hd'n : d' n = max d₀ 1 := Function.update_self _ _ _
      have hA : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d' (n + 1) = _root_.Desingularization.FunctorialResolution.Composition.composedIdeal π₁ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d n) J (max d₀ 1) := by
        rw [show n + 1 = m + 2 from rfl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ, ← hn, hcg, hd'n]
      have hNBl2 := hd₀ (max d₀ 1) (le_max_left _ _)
      obtain ⟨ν', hν'w, hν'⟩ := hNBl _ _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W n) ((R.tower W).c n) ((R.tower W).π n) π₂
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W n) (hok n).2.1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isBlowup_of_isBlowupAlong ((R.tower W).blowup n)) hπ₂
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R W (n + 1)
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R W (n + 1)
      obtain ⟨e, he⟩ := hNU _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W (n + 1)) ν' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W (n + 1)) hν'
      refine ⟨d', ?_, ?_⟩
      · have hcomp : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W (n + 1) ≫ (R.tower W).p (n + 1) = e.hom ≫ π₂ ≫ π₁ := by
          rw [← he, ← (R.tower W).π_p n, hπ₁]
          simp only [Category.assoc]
          rw [← Category.assoc ν', hν'w, Category.assoc]
        rw [hcomp, hA]
        exact _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iso_comp e hNBl2
      · rw [hA]
        have hsurj : Function.Surjective π₁.base := by
          rw [hπ₁, Scheme.Hom.comp_base, TopCat.coe_comp]
          exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.projection_surjective R W n).comp (_root_.Desingularization.FunctorialResolution.NormalizedTower.surjective_of_isNormalization (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W n))
        have hne : max d₀ 1 ≠ 0 := by omega
        show ((Scheme.IdealSheafData.map _ π₁).support : Set W.variety.X) = _
        rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure,
          Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_pow _ _ hne,
          TopologicalSpace.Closeds.coe_sup, Set.image_union, Scheme.IdealSheafData.support_comap,
          TopologicalSpace.Closeds.coe_preimage, Set.image_preimage_eq _ hsurj, hS]
        have hT : π₁.base '' (J.support : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE W n)) ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hJ, Scheme.IdealSheafData.support_comap] at hx
          rw [hπ₁, Scheme.Hom.comp_apply]
          exact (hok n).1 hx
        rw [Set.union_eq_left.2 hT]
        exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isClosed_nonNormalCrossingsLocus R hj W).closure_eq

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
