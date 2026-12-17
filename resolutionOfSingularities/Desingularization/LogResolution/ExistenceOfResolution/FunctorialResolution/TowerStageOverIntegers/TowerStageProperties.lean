import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocusOpen
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecreases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.TowerStageProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageSupport.support_initial_center_eq_preimage_singular_locus {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (hcl : IsClosed (R.singularImage W)) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support : Set ((R.T W).Y j)) = (R.T W).p j ⁻¹' R.singularImage W := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.tower_stage_properties : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageNormalAwayFromSingularLocus.{u} := by
  intro j R W w _hw
  obtain ⟨Rg, hR, hT⟩ := R.ok W
  obtain ⟨-, -, -, hprop, -, hdense, hiso⟩ := hT j
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isNoetherian_intVariety W
  have hYn : IsNoetherian ((R.T W).Y j) := by
    have : IsLocallyNoetherian ((R.T W).Y j) :=
      LocallyOfFiniteType.isLocallyNoetherian ((R.T W).p j)
    have : CompactSpace ((R.T W).Y j) :=
      QuasiCompact.compactSpace_of_compactSpace ((R.T W).p j)
    exact {}
  have hcl : IsClosed (R.singularImage W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.singular_image_closed _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isOpen_regularLocus j R W
  have hsupp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageSupport.support_initial_center_eq_preimage_singular_locus R W hcl
  have hdisj : ∀ y : (R.T W).Y j, (R.T W).p j y ∈ R.singularImage W → (R.T W).p j y ∉ Rg := by
    rintro y ⟨x, hx, hxy⟩ hyR
    rw [← hxy] at hyR
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_of_isIso_restrict _ Rg hiso x hyR ((hR _).1 hyR))
  refine ⟨hYn, hcl, ?_, hsupp.subset, ?_⟩
  · rw [hsupp, (hcl.preimage ((R.T W).p j).continuous).isNowhereDense_iff,
      Set.eq_empty_iff_forall_notMem]
    intro y hy
    by_contra
    have hne : (interior ((R.T W).p j ⁻¹' R.singularImage W)).Nonempty := ⟨y, hy⟩
    obtain ⟨z, hz1, hz2⟩ := hdense.inter_open_nonempty _ isOpen_interior hne
    have hz3 : z ∈ (R.T W).p j ⁻¹' R.singularImage W := interior_subset hz1
    exact hdisj z hz3 hz2
  · intro x hx
    have hreg : IsRegularLocalRing (((R.T W).Y j).presheaf.stalk x) := by
      by_contra hn
      apply hx
      rw [← SetLike.mem_coe, hsupp]
      exact ⟨x, hn, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.TowerStageProperties
