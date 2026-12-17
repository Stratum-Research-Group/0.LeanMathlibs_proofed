import Desingularization.FunctorialResolution.FunctorialBlowupTower.ClosedSupportTransfer
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial IsLocalRing

universe u

namespace Desingularization.FunctorialResolution.FunctorialBlowupTower

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

theorem generic_of_admissible [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) (hLS : Ingredients.LocalizationStalkIso.{u}) : LocalChoice.GenericOfAdmissible R := by
  intro V W a w ξ haw hξ J hok
  have hwS : w ∈ R.singularImage W := by
    rw [R.singularLocus_eq_preimage hRS a]
    show a.f w ∈ R.singularImage V
    rw [haw]
    exact hξ.1
  refine ⟨hwS, fun x hx hxw ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨q, hq⟩ : (R.T W).toBase j z ∈ Set.range (W.scheme.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]
    exact hxw
  obtain ⟨z', h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.T W).toBase j)
    (g := W.scheme.fromSpecStalk w) z q hq.symm
  have hnot : z' ∉ J.support := by
    intro hs
    have hc : R.localSchemeToSpecStalk W w z' = closedPoint _ := hok.1 hs
    apply hne
    rw [← hq, ← h2]
    show W.scheme.fromSpecStalk w (R.localSchemeToSpecStalk W w z') = w
    rw [hc, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨B, π, hbl, hreg⟩ := hok.2
  have hr : IsRegularLocalRing ((pullback ((R.T W).toBase j) (W.scheme.fromSpecStalk w)).presheaf.stalk z') :=
    isRegularLocalRing_stalk_of_isBlowup_of_not_mem_support π J hbl hreg z' hnot
  have := hLS _ _ ((R.T W).toBase j) w z'
  apply hz
  have hr2 := IsRegularLocalRing.of_ringEquiv
    (asIso ((pullback.fst ((R.T W).toBase j) (W.scheme.fromSpecStalk w)).stalkMap z')).symm.commRingCatIsoToRingEquiv
  rw [h1] at hr2
  exact hr2

theorem admissible_ascends [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) (hRU : Ingredients.RegularAscendsAlongSmooth.{u}) : LocalChoice.AdmissibleAscends R := by
  intro X Y b y ξ hb hy hξ J hok
  refine ⟨R.closed_support_ascends hRS b y ξ hb hy hξ J hok.1, ?_⟩
  subst hb
  obtain ⟨B, π, hbl, hreg⟩ := hok.2
  have := R.flat_localMap b y
  refine ⟨_, pullback.snd π (R.localSchemeMap b y), isBlowup_pullback_of_flat _ _ _ π J (R.localSchemeMap b y) hbl, ?_⟩
  have sq := (IsPullback.of_hasPullback π (R.localSchemeMap b y)).paste_vert (R.localMap_isPullback b y)
  have := b.smooth
  have hP := hRU X.scheme Y.scheme B b.f y (π ≫ R.localSchemeToSpecStalk X (b.f y)) hreg
  exact regular_of_isIso sq.isoPullback.hom hP

theorem admissible_descends (hRD : Ingredients.RegularDescendsAlongSmooth.{u}) : LocalChoice.AdmissibleDescends R := by
  intro X Y b y ξ hb hy hξ J hok
  refine ⟨R.closed_support_descends b y ξ hb J hok.1, ?_⟩
  subst hb
  obtain ⟨B₁, π₁, hbl₁, hreg₁⟩ := hok.2
  obtain ⟨B₀, π₀, hbl₀⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf (R.localScheme X (b.f y)) J
  have hbl₀' : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π₀ J := hbl₀
  have := R.flat_localMap b y
  have := R.surjective_localMap b y
  have hbl' := isBlowup_pullback_of_flat _ _ _ π₀ J (R.localSchemeMap b y) hbl₀'
  have hreg' := regular_of_isBlowup_of_isBlowup hbl₁ hbl' hreg₁
  refine ⟨B₀, π₀, hbl₀', ?_⟩
  have : Surjective (pullback.fst π₀ (R.localSchemeMap b y)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback π₀ (R.localSchemeMap b y)).flip ‹_›
  have sq := (IsPullback.of_hasPullback π₀ (R.localSchemeMap b y)).paste_vert (R.localMap_isPullback b y)
  have := b.smooth
  have hs : Surjective (pullback.fst (π₀ ≫ R.localSchemeToSpecStalk X (b.f y)) (Spec.map (b.f.stalkMap y))) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨s, hs⟩ := (pullback.fst π₀ (R.localSchemeMap b y)).surjective t
    refine ⟨sq.isoPullback.hom s, ?_⟩
    have e1 := sq.isoPullback_hom_fst
    have e2 : (sq.isoPullback.hom ≫ pullback.fst _ _) s = t := by rw [e1]; exact hs
    exact e2
  have hi : IsIso sq.isoPullback.inv := ⟨⟨sq.isoPullback.hom, by simp, by simp⟩⟩
  exact hRD X.scheme Y.scheme B₀ b.f y (π₀ ≫ R.localSchemeToSpecStalk X (b.f y)) hs (@regular_of_isIso _ _ sq.isoPullback.inv hi hreg')

end Desingularization.FunctorialResolution.FunctorialBlowupTower
