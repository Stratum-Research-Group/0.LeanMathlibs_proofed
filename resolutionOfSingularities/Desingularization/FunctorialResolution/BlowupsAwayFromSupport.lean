import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIso
import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupChartLocalToGlobal
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.SpecBlowupChart
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

lemma mem_effectiveCartierLocus_of_not_mem_support {X : Scheme.{u}} (a : X.IdealSheafData) (x : X) (hx : x ∉ a.support) :
    x ∈ Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus a := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.affineOpens := ⟨V, hV⟩
  have hxU : x ∈ U.1 := hxV
  have hz : x ∉ X.zeroLocus (U := U.1) (a.ideal U) := fun h => hx ((a.mem_support_iff_of_mem hxU).2 h)
  simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not] at hz
  obtain ⟨s, hs, hxs⟩ := hz
  have hVU : X.affineBasicOpen s ≤ U := X.affineBasicOpen_le s
  have hmem := a.ideal_le_comap_ideal hVU hs
  have hunit : IsUnit (X.presheaf.map (homOfLE hVU).op s) :=
    X.toRingedSpace.isUnit_res_basicOpen s
  have htop : a.ideal (X.affineBasicOpen s) = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmem hunit
  unfold Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus
  exact ⟨X.affineBasicOpen s, 1, hxs, one_mem _, by rw [htop, Ideal.span_singleton_one]⟩

private lemma isRegularLocalRing_of_isIso_hom {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f]
    (h : IsRegularLocalRing R) : IsRegularLocalRing S :=
  haveI := h; IsRegularLocalRing.of_ringEquiv (asIso f).commRingCatIsoToRingEquiv

private lemma isRegularLocalRing_of_isIso_hom' {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f]
    (h : IsRegularLocalRing S) : IsRegularLocalRing R :=
  isRegularLocalRing_of_isIso_hom (inv f) h

lemma isRegularLocalRing_stalk_of_isBlowup_of_not_mem_support {X B : Scheme.{u}} (π : B ⟶ X) (J : X.IdealSheafData) (hbl : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π J)
    (hreg : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) (x : X) (hx : x ∉ J.support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have hbl' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J := hbl
  let U : X.Opens := J.support.compl
  have hxU : x ∈ U := hx
  have hcomap : J.comap U.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext y
    simp [Scheme.IdealSheafData.support_comap, U]
    exact y.2
  have hP := hbl'.pullback_snd_of_isOpenImmersion U.ι
  rw [hcomap] at hP
  haveI : IsIso (pullback.snd π U.ι) := hP.isIso_of_top
  let y : U.toScheme := ⟨x, hxU⟩
  let p := (inv (pullback.snd π U.ι)).base y
  have hp : (pullback.snd π U.ι).base p = y := by
    simp [p, ← Scheme.Hom.comp_apply]
  have h1 : IsRegularLocalRing ((pullback π U.ι).presheaf.stalk p) :=
    isRegularLocalRing_of_isIso_hom ((pullback.fst π U.ι).stalkMap p) (hreg _)
  have h2 : IsRegularLocalRing (U.toScheme.presheaf.stalk ((pullback.snd π U.ι).base p)) :=
    isRegularLocalRing_of_isIso_hom' ((pullback.snd π U.ι).stalkMap p) h1
  have h3 : IsRegularLocalRing (X.presheaf.stalk (U.ι.base ((pullback.snd π U.ι).base p))) :=
    isRegularLocalRing_of_isIso_hom' (U.ι.stalkMap _) h2
  have hx' : U.ι.base ((pullback.snd π U.ι).base p) = x := by
    rw [hp]; rfl
  rw [hx'] at h3
  exact h3

end Desingularization.FunctorialResolution
