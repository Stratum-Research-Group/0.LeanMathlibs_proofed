import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.FunctorialResolution.RegularityAndDifferentials.FreeDifferentials
import Desingularization.FunctorialResolution.CanonicalLocalCenters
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.RegularityAlongSmooth

theorem smooth_factorization_over_stalk (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))) :
    ∃ (P' : Scheme.{u}) (g : P' ⟶ B) (_ : Smooth g) (m : pullback h (Spec.map (f.stalkMap y)) ⟶ P'),
      m ≫ g = pullback.fst h (Spec.map (f.stalkMap y)) ∧ ∀ b', IsIso (m.stalkMap b') := by
  let ι : Spec (Y.presheaf.stalk y) ⟶ pullback f (X.fromSpecStalk (f y)) :=
    pullback.lift (Y.fromSpecStalk y) (Spec.map (f.stalkMap y)) (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  have hιs : ι ≫ pullback.snd _ _ = Spec.map (f.stalkMap y) := pullback.lift_snd _ _ _
  have hιf : ι ≫ pullback.fst _ _ = Y.fromSpecStalk y := pullback.lift_fst _ _ _
  have : IsPreimmersion (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) := by rw [hιf]; infer_instance
  have : Flat (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) := by rw [hιf]; exact flat_fromSpecStalk Y y
  have : IsPreimmersion ι := IsPreimmersion.of_comp ι (pullback.fst _ _)
  have : Flat ι := by
    refine Flat.of_stalkMap ι fun w => ?_
    have h1 := Flat.stalkMap (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) w
    rw [Scheme.Hom.stalkMap_comp] at h1
    have := localization_stalk_iso _ _ f (f y) (ι w)
    have e : ι.stalkMap w = inv ((pullback.fst f (X.fromSpecStalk (f y))).stalkMap (ι w)) ≫
        ((pullback.fst f (X.fromSpecStalk (f y))).stalkMap (ι w) ≫ ι.stalkMap w) := by simp
    rw [e, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) h1
  let m : pullback h (Spec.map (f.stalkMap y)) ⟶ pullback h (pullback.snd f (X.fromSpecStalk (f y))) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι) (by rw [Category.assoc, hιs, pullback.condition])
  have hm : m ≫ pullback.fst _ _ = pullback.fst h (Spec.map (f.stalkMap y)) := pullback.lift_fst _ _ _
  have sq : IsPullback m (pullback.snd h (Spec.map (f.stalkMap y)))
      (pullback.snd h (pullback.snd f (X.fromSpecStalk (f y)))) ι := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [hm, hιs]
    exact IsPullback.of_hasPullback _ _
  have : Flat m := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) sq.flip ‹_›
  have : IsPreimmersion m :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsPreimmersion) sq.flip ‹_›
  exact ⟨_, pullback.fst _ _, inferInstance, m, hm, fun b' => isIso_stalkMap_of_flat_preimmersion m b'⟩

theorem regular_ascends_along_smooth : Ingredients.RegularAscendsAlongSmooth.{u} := by
  intro X Y B f _ y h hB b'
  obtain ⟨P', g, _, m, -, hiso⟩ := smooth_factorization_over_stalk X Y B f y h
  have := hiso b'
  have h1 : IsRegularLocalRing (P'.presheaf.stalk (m b')) :=
    (regular_stalk_iff_of_smooth RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber g (m b')).mp (hB (g (m b')))
  exact IsRegularLocalRing.of_ringEquiv (asIso (m.stalkMap b')).commRingCatIsoToRingEquiv

theorem regular_descends_along_smooth : Ingredients.RegularDescendsAlongSmooth.{u} := by
  intro X Y B f _ y h hs hP b
  obtain ⟨P', g, _, m, hm, hiso⟩ := smooth_factorization_over_stalk X Y B f y h
  obtain ⟨b', hb'⟩ := hs.surj b
  have := hiso b'
  have := hP b'
  have h1 : IsRegularLocalRing (P'.presheaf.stalk (m b')) :=
    IsRegularLocalRing.of_ringEquiv (asIso (m.stalkMap b')).commRingCatIsoToRingEquiv.symm
  have h2 := (regular_stalk_iff_of_smooth RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber g (m b')).mpr h1
  have hb : g (m b') = b := by rw [← Scheme.Hom.comp_apply, hm, hb']
  rwa [hb] at h2

theorem local_choice_of_roofs_and_descent (hSpan : Ingredients.ExistsSmoothSpanOfGenericPoints.{u}) (hKF : Ingredients.KernelFlatBaseChangeAffine.{u}) (hPE : Ingredients.PairPullbackEquality.{u}) : Ingredients.ExistsCanonicalLocalCenters.{u} :=
  Desingularization.FunctorialResolution.exists_canonical_local_centers_of_steps hSpan RegularityAndDifferentials.regular_iff_free_differentials hKF localization_stalk_iso regular_ascends_along_smooth regular_descends_along_smooth hPE

end Desingularization.FunctorialResolution.RegularityAlongSmooth
