import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.ClosedSingularImage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.RegularityOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecreases
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.singular_image_closed (hro : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusClosed.{u} :=
  fun _ R V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isClosed_singularImage R hro V

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.singular_locus_decreases (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (hro : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDrops.{u} := by
  intro j R J R' hcan hok hpre V
  obtain ⟨e, he_p, -, -, hc⟩ := hpre V
  have hβp : ((R'.T V).π j ≫ (e j le_rfl).hom) ≫ (R.T V).p j = (R'.T V).p (j + 1) := by
    rw [Category.assoc, he_p j le_rfl, (R'.T V).π_p j]
  have hβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong ((R'.T V).π j ≫ (e j le_rfl).hom) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) := by
    have h0 := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.comp_iso_hom (π := (R'.T V).π j) (I := (R'.T V).c j)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong ((R'.T V).blowup j)) (e j le_rfl)
    rw [hc, ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h0
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowupAlong_of_isBlowup h0
  generalize (R'.T V).π j ≫ (e j le_rfl).hom = β at hβp hβ
  have hVn : IsLocallyNoetherian V.X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isLocallyNoetherian_intVariety V
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    by_contra hx
    have hZc : IsClosed ((R.T V).p j ⁻¹' R.singularImage V) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isClosed_singularImage R hro V).preimage ((R.T V).p j).continuous
    have hzZ : β y ∉ (R.T V).p j ⁻¹' R.singularImage V := by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hβp]; exact hx
    have hreg : IsRegularLocalRing (((R.T V).Y j).presheaf.stalk (β y)) := by
      by_contra hn
      exact hx ⟨β y, hn, by rw [← Scheme.Hom.comp_apply, hβp]⟩
    have hz : β y ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support := by
      obtain ⟨_, ⟨U0, hU0, rfl⟩, hzU0, hU0Z⟩ :=
        ((R.T V).Y j).isBasis_affineOpens.exists_subset_of_mem_open hzZ hZc.isOpen_compl
      have : Finite {ξ : V.X // R.IsGenericSingular V ξ} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.finite_genericSingular R hro V).to_subtype
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.notMem_support_iInf _ ⟨U0, hU0⟩ (β y) hzU0 fun ξ => ?_
      have hqc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.quasiCompact_subschemeι_comp_pullbackFst ((R.T V).p j) ξ.1 (J V ξ.1 ξ.2)
      refine @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.ker_ideal_eq_top _ _ _ hqc ⟨U0, hU0⟩ fun q hq => hU0Z hq ?_
      show (R.T V).p j _ ∈ R.singularImage V
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.image_eq_of_support_in_closed_fiber ((R.T V).p j) ξ.1 (J V ξ.1 ξ.2) (hok V ξ.1 ξ.2).1 q]
      exact ξ.2.1
    exact hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.regular_off_center β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) hβ y hz hreg)
  · rintro ξ hξ ⟨y, hy, hyξ⟩
    obtain ⟨B, πB, hB, hBreg⟩ := (hok V ξ hξ).2
    have hJ := h2 j R J hcan hok V ξ hξ
    have hB' := (congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πB) hJ).mpr hB
    refine hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.regular_of_regular_local_blowup ((R.T V).p j) ξ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) hβ πB hB' hBreg y ?_)
    rw [← Scheme.Hom.comp_apply, hβp]; exact hyξ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecreases
