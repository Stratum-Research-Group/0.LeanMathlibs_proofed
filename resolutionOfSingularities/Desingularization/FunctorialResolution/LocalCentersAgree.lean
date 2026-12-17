import Desingularization.FunctorialResolution.SelfFiberProduct.FactorizationThroughTower
import Desingularization.FunctorialResolution.GenericFiberKernels
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.ReducedFibers.SmoothBaseChange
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

private lemma le_ker_of_iInf_ker_eq_bot {P Q : Scheme.{u}} (ι : Q ⟶ P) {κ : Type*} {W : κ → Scheme.{u}}
    (h : ∀ i, W i ⟶ Q) (hbot : ⨅ i, (h i).ker = ⊥) (J : P.IdealSheafData)
    (hJ : ∀ i, J.comap (h i ≫ ι) = ι.ker.comap (h i ≫ ι)) : J ≤ ι.ker := by
  have hker : ι.ker = ⨅ i, (h i ≫ ι).ker := by
    rw [← Scheme.IdealSheafData.map_bot, ← hbot, (Scheme.IdealSheafData.map_gc ι).u_iInf]
    simp only [Scheme.IdealSheafData.map_ker]
  rw [hker]
  refine le_iInf fun i => ?_
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, hJ i,
    Scheme.IdealSheafData.comap_comp]
  calc (ι.ker.comap ι).comap (h i) ≤ (⊥ : Q.IdealSheafData).comap (h i) := by
        refine Scheme.IdealSheafData.comap_mono (h i) ?_
        have := Scheme.IdealSheafData.comap_map_le (⊥ : Q.IdealSheafData) ι
        rwa [Scheme.IdealSheafData.map_bot] at this
    _ = ⊥ := Scheme.IdealSheafData.comap_bot _

theorem comap_snd_le_comap_fst [PerfectField k] (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) (hAG : SmoothBaseChangeOfTower.GenericFiberKernelsTrivialOfFlat.{u})
    {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme) (hy : R.IsGenericSingularPoint Y y)
    (I : (R.localScheme Y y).IdealSheafData) (hok : R.IsResolvingLocalCenter Y y I)
    (hinv : ∀ (Z : Desingularization.Functorial.Variety k) (z : Z.scheme), R.IsGenericSingularPoint Z z → ∀ (c d : SmoothMorphism Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) :
    I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y)) ≤
      I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) := by
  classical
  haveI := (firstProjection hSR b).smooth
  haveI := (secondProjection hSR b).smooth
  haveI := SpecStalkMap.flat_fromSpecStalk Y.scheme y
  haveI := Y.locally_of_finite_type
  haveI : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  haveI : Flat (fiberOverStalkToVariety hSR b y) := by
    unfold fiberOverStalkToVariety; infer_instance
  have hred : IsReduced ((fiberOverStalkToVariety hSR b y).fiber y) :=
    ReducedFibers.fiber_isReduced_of_smooth_baseChange _ _ _ (firstProjection hSR b).f
      (secondProjection hSR b).f y y
  have hpb := (IsPullback.of_hasPullback (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y))
    I.subschemeι).flip.paste_vert (localPullback_isPullback R hSR b y)
  have hg : ∀ z : I.subscheme, (I.subschemeι ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y) z = y := by
    intro z
    have hz : I.subschemeι z ∈ (I.support : Set (R.localScheme Y y)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    have hc : R.localSchemeToSpecStalk Y y (I.subschemeι z) = IsLocalRing.closedPoint _ := hok.1 hz
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [hc, Scheme.fromSpecStalk_closedPoint]
  let T := {x' : fiberOverStalk hSR b y // fiberOverStalkToVariety hSR b y x' = y ∧
    ∀ y' : fiberOverStalk hSR b y, fiberOverStalkToVariety hSR b y y' = y → y' ⤳ x' → y' = x'}
  have hbot := hAG Y.scheme (fiberOverStalk hSR b y) I.subscheme _ (fiberOverStalkToVariety hSR b y) y hred
    _ _ _ hpb hg T (fun t => t.1) (fun x' hx' hmin => ⟨⟨x', hx', hmin⟩, rfl⟩)
  refine le_ker_of_iInf_ker_eq_bot _ _ hbot _ fun t => ?_
  obtain ⟨x, hx, hmin⟩ := t
  have hc := firstProjection_pointOfFiber hSR b y x hx
  have hd := secondProjection_pointOfFiber R hSR b y hy x hx
  have hz := generic_pointOfFiber R hSR b y hy x hx hmin
  have hfac := factorLocal_comp_localPairMap R hSR b y
    (pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι) x hc hd
  have hker : (pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι).ker =
      I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) := rfl
  dsimp only
  rw [hker, ← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_localPairMap_fst_eq_snd R hSR b y I hinv _ hc hd hz]

theorem local_centers_agree_at [PerfectField k] (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) (hAG : SmoothBaseChangeOfTower.GenericFiberKernelsTrivialOfFlat.{u}) :
    LocalChoice.PairPullbackEquality R := by
  intro X Y b y ξ hb hy _ I hok hinv
  subst hb
  have h1 : I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) =
      (I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y))).comap
        (pullbackSymmetry (R.localSchemeMap b y) (R.localSchemeMap b y)).hom := by
    rw [← Scheme.IdealSheafData.comap_comp, pullbackSymmetry_hom_comp_snd]
  have h2 : I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y)) =
      (I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y))).comap
        (pullbackSymmetry (R.localSchemeMap b y) (R.localSchemeMap b y)).hom := by
    rw [← Scheme.IdealSheafData.comap_comp, pullbackSymmetry_hom_comp_fst]
  have hle := comap_snd_le_comap_fst R hSR hAG b y hy I hok hinv
  show I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) =
    I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y))
  refine le_antisymm ?_ hle
  calc I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y))
        = _ := h1
    _ ≤ _ := Scheme.IdealSheafData.comap_mono _ hle
    _ = _ := h2.symm

end Desingularization.FunctorialResolution.SelfFiberProduct

namespace Desingularization.FunctorialResolution

theorem local_centers_agree_on_fiber_square_of_flat_generic (hAG : SmoothBaseChangeOfTower.GenericFiberKernelsTrivialOfFlat.{u}) : Ingredients.PairPullbackEquality.{u} := by
  intro k _ _ p _ _ j R
  exact SelfFiberProduct.local_centers_agree_at R
    ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced hAG

theorem local_centers_agree_on_fiber_square : Ingredients.PairPullbackEquality.{u} := by
  exact local_centers_agree_on_fiber_square_of_flat_generic generic_fiber_kernels_trivial_of_flat

end Desingularization.FunctorialResolution
