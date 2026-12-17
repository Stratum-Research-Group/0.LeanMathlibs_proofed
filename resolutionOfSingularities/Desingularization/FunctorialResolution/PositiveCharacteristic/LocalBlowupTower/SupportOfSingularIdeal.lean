import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LocalBlowupTower.EffectiveCartierSupport
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SupportOfSingularIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_singularIdeal_iff (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (hcl : IsClosed (R.unresolvedLocus W))
    (y : W.variety.X) : y ∈ (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support ↔ y ∈ R.unresolvedLocus W := by
  have hclosed : IsClosed (W.variety.X.toSpecΓ '' R.unresolvedLocus W) := W.variety.X.toSpecΓ.isClosedMap _ hcl
  have hzero : PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W : Set Γ(W.variety.X, ⊤)) = W.variety.X.toSpecΓ '' R.unresolvedLocus W := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal, _root_.Desingularization.FunctorialResolution.SingularLocusIdeal.span_vanishing_eq, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hclosed.closure_eq
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, ← Scheme.toSpecΓ_preimage_zeroLocus]
  simp only [Set.mem_preimage, hzero]
  exact W.variety.X.toSpecΓ.isOpenEmbedding.injective.mem_set_image

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.eq_closedPoint_of_mem_support (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (hcl : IsClosed (R.unresolvedLocus W))
    (w : W.variety.X) (hw : R.IsGenericUnresolvedPoint W w) (x : R.localStage W w)
    (hx : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w x ∈ (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support) :
    R.localStageToSpecStalk W w x = IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w) := by
  have hsing : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w x ∈ R.unresolvedLocus W := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_singularIdeal_iff R W hcl _).1 hx
  have hspec : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w x ⤳ w := by
    have hr : W.variety.X.fromSpecStalk w (R.localStageToSpecStalk W w x) ∈ Set.range (W.variety.X.fromSpecStalk w) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    simpa [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety] using hr
  have heq := hw.2 _ hsing hspec
  apply (W.variety.X.fromSpecStalk w).isEmbedding.injective
  rw [Scheme.fromSpecStalk_closedPoint]
  simpa [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety] using heq

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.support_extended_singularIdeal_eq_closedFiber (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (hcl : IsClosed (R.unresolvedLocus W))
    (w : W.variety.X) (hw : R.IsGenericUnresolvedPoint W w) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w := by
  ext x
  rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap]
  refine ⟨_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.eq_closedPoint_of_mem_support R W hcl w hw x, fun hx => ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_singularIdeal_iff R W hcl]
  have hpt : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w x = w := by
    change W.variety.X.fromSpecStalk w (R.localStageToSpecStalk W w x) = w
    rw [show R.localStageToSpecStalk W w x = IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w) from hx,
      Scheme.fromSpecStalk_closedPoint]
  rw [hpt]
  exact hw.1

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_of_not_normal (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (hcl : IsClosed (R.unresolvedLocus W))
    (w : W.variety.X) (x : R.localStage W w)
    (hx : ¬ (IsDomain ((R.localStage W w).presheaf.stalk x) ∧ IsIntegrallyClosed ((R.localStage W w).presheaf.stalk x))) :
    x ∈ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support := by
  have hiso : IsIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w).stalkMap x) := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.localization_stalk_iso W.variety.X _ ((R.tower W).p j) w x
  have hbad : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus W (R.tower W) j := by
    intro hg
    obtain ⟨hr, -⟩ := hg
    have hreg : IsRegularLocalRing ((R.localStage W w).presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (asIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w).stalkMap x)).commRingCatIsoToRingEquiv
    exact hx ⟨_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩
  have hsing : (R.tower W).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w x) ∈ R.unresolvedLocus W := ⟨_, hbad, rfl⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_singularIdeal_iff R W hcl]
  have hpt : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w x = (R.tower W).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w x) := by
    have hc : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w ≫ (R.tower W).p j = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w := pullback.condition
    rw [← hc, Scheme.Hom.comp_apply]
  rw [hpt]
  exact hsing

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SupportOfSingularIdeal
