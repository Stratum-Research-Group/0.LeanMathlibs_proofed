import Desingularization.FunctorialResolution.LocalChoice.IdealDescent
import Desingularization.FunctorialResolution.FunctorialBlowupTower.ClosedSupportTransfer
import Desingularization.FunctorialResolution.SmoothSpanOfGenericPoints
import Desingularization.FunctorialResolution.GenericPointsFlat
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.SelfFiberProduct

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

noncomputable def fiberSquare (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) : Desingularization.Functorial.Variety k := smoothSpanVariety hSR b b

noncomputable def firstProjection (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) : SmoothMorphism (fiberSquare hSR b) Y :=
  ⟨pullback.fst b.f b.f, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.f b.f).flip ‹_›, rfl⟩

noncomputable def secondProjection (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) : SmoothMorphism (fiberSquare hSR b) Y :=
  ⟨pullback.snd b.f b.f, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.f b.f) ‹_›, by
    show pullback.snd b.f b.f ≫ Y.structureMap = pullback.fst b.f b.f ≫ Y.structureMap
    rw [← b.overK, ← Category.assoc, ← pullback.condition, Category.assoc]⟩

lemma firstProjection_f (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) :
    (firstProjection hSR b).f = pullback.fst b.f b.f := rfl

lemma secondProjection_f (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) :
    (secondProjection hSR b).f = pullback.snd b.f b.f := rfl

lemma fst_comp_eq_snd_comp (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) :
    (firstProjection hSR b).f ≫ b.f = (secondProjection hSR b).f ≫ b.f := by
  rw [firstProjection_f, secondProjection_f]
  exact pullback.condition

lemma generic_fiberSquare [PerfectField k] (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme)
    (hy : R.IsGenericSingularPoint Y y) (z : (fiberSquare hSR b).scheme) (hz : (firstProjection hSR b).f z = y)
    (hmin : ∀ z' : (fiberSquare hSR b).scheme, (firstProjection hSR b).f z' = y → z' ⤳ z → z' = z) : R.IsGenericSingularPoint (fiberSquare hSR b) z := by
  have hpre := singularLocus_eq_preimage_smooth R (firstProjection hSR b)
  unfold FunctorialBlowupTower.IsGenericSingularPoint at hy ⊢
  obtain ⟨hyS, hyMin⟩ := hy
  refine ⟨?_, fun z' hz' hsp => ?_⟩
  · rw [hpre, Set.mem_preimage, hz]
    exact hyS
  · rw [hpre, Set.mem_preimage] at hz'
    have himg : (firstProjection hSR b).f z' ⤳ y := by
      rw [← hz]
      exact hsp.map (firstProjection hSR b).f.continuous
    exact hmin z' (hyMin _ hz' himg) hsp

lemma localMapAt_fst_comp_eq_snd_comp (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme)
    (hb : b.f y = ξ) (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) :
    R.localSchemeMapOfEq (firstProjection hSR b) z y hc ≫ R.localSchemeMapOfEq b y ξ hb = R.localSchemeMapOfEq (secondProjection hSR b) z y hd ≫ R.localSchemeMapOfEq b y ξ hb := by
  rw [← R.localMapAt_comp (firstProjection hSR b) b z y ξ hc hb,
    ← R.localMapAt_comp (secondProjection hSR b) b z y ξ hd hb]
  exact R.localMapAt_congr _ _ (fst_comp_eq_snd_comp hSR b) _ _ _ _

end Desingularization.FunctorialResolution.SelfFiberProduct
