import Desingularization.FunctorialResolution.SelfFiberProduct.FiberSquare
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

section

variable (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme)

noncomputable abbrev fiberOverStalk : Scheme.{u} := pullback (secondProjection hSR b).f (Y.scheme.fromSpecStalk y)

noncomputable abbrev fiberOverStalkToVariety : fiberOverStalk hSR b y ⟶ Y.scheme := pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) ≫ (firstProjection hSR b).f

noncomputable abbrev localToTower (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : R.localScheme V ξ ⟶ (R.T V).stage j := pullback.fst _ _

instance mono_localToTower (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : Mono (localToTower R V ξ) :=
  inferInstanceAs (Mono (pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ)))

lemma local_hom_ext {W : Scheme.{u}} {u v : W ⟶ R.localScheme Y y}
    (h : u ≫ localToTower R Y y = v ≫ localToTower R Y y) :
    u = v := by
  exact (cancel_mono (localToTower R Y y)).1 h

lemma towerLevel_hom_ext {W : Scheme.{u}} {u v : W ⟶ (R.T Y).stage j} (h1 : u ≫ R.map b j = v ≫ R.map b j)
    (h2 : u ≫ (R.T Y).toBase j = v ≫ (R.T Y).toBase j) : u = v := by
  exact (R.map_isPullback_unique b j).1.hom_ext h1 h2

lemma localMap_comp_localToTower {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) :
    R.localSchemeMap a w ≫ localToTower R V (a.f w) = localToTower R W w ≫ R.map a j := by
  unfold FunctorialBlowupTower.localSchemeMap
  exact pullback.lift_fst _ _ _

lemma localToTower_comp_projection : localToTower R Y y ≫ (R.T Y).toBase j =
    R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y := by
  unfold FunctorialBlowupTower.localSchemeToSpecStalk
  exact pullback.condition

lemma localToTower_comp_comm : localToTower R Y y ≫ (R.T Y).toBase j ≫ b.f =
    R.localSchemeMap b y ≫ localToTower R X (b.f y) ≫ (R.T X).toBase j := by
  rw [← Category.assoc (R.localSchemeMap b y), localMap_comp_localToTower, Category.assoc,
    R.map_comp_projection]

noncomputable def localLift (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) {W : Scheme.{u}} (u : W ⟶ (R.T V).stage j)
    (v : W ⟶ Spec (V.scheme.presheaf.stalk ξ)) (h : u ≫ (R.T V).toBase j = v ≫ V.scheme.fromSpecStalk ξ) : W ⟶ R.localScheme V ξ :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma localLift_localToTower (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) {W : Scheme.{u}} (u : W ⟶ (R.T V).stage j)
    (v : W ⟶ Spec (V.scheme.presheaf.stalk ξ)) (h : u ≫ (R.T V).toBase j = v ≫ V.scheme.fromSpecStalk ξ) :
    localLift R V ξ u v h ≫ localToTower R V ξ = u := by
  unfold localLift
  exact pullback.lift_fst u v h

@[reassoc (attr := simp)]
lemma localLift_localToSpec (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) {W : Scheme.{u}} (u : W ⟶ (R.T V).stage j)
    (v : W ⟶ Spec (V.scheme.presheaf.stalk ξ)) (h : u ≫ (R.T V).toBase j = v ≫ V.scheme.fromSpecStalk ξ) :
    localLift R V ξ u v h ≫ R.localSchemeToSpecStalk V ξ = v := by
  unfold localLift FunctorialBlowupTower.localSchemeToSpecStalk
  exact pullback.lift_snd u v h

noncomputable def fiberSquareLift {W : Scheme.{u}} (u v : W ⟶ Y.scheme) (h : u ≫ b.f = v ≫ b.f) : W ⟶ (fiberSquare hSR b).scheme :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma fiberSquareLift_firstProjection {W : Scheme.{u}} (u v : W ⟶ Y.scheme) (h : u ≫ b.f = v ≫ b.f) :
    fiberSquareLift hSR b u v h ≫ (firstProjection hSR b).f = u := by
  exact pullback.lift_fst u v h

@[reassoc (attr := simp)]
lemma fiberSquareLift_secondProjection {W : Scheme.{u}} (u v : W ⟶ Y.scheme) (h : u ≫ b.f = v ≫ b.f) :
    fiberSquareLift hSR b u v h ≫ (secondProjection hSR b).f = v := by
  exact pullback.lift_snd u v h

lemma fiberSquare_hom_ext {W : Scheme.{u}} {u v : W ⟶ (fiberSquare hSR b).scheme} (h1 : u ≫ (firstProjection hSR b).f = v ≫ (firstProjection hSR b).f)
    (h2 : u ≫ (secondProjection hSR b).f = v ≫ (secondProjection hSR b).f) : u = v := by
  exact pullback.hom_ext (f := b.f) (g := b.f) h1 h2

noncomputable def localPullbackToFiber : pullback (R.localSchemeMap b y) (R.localSchemeMap b y) ⟶ fiberOverStalk hSR b y :=
  pullback.lift
    (fiberSquareLift hSR b (pullback.fst _ _ ≫ localToTower R Y y ≫ (R.T Y).toBase j)
      (pullback.snd _ _ ≫ localToTower R Y y ≫ (R.T Y).toBase j)
      (by simp only [Category.assoc]; rw [localToTower_comp_comm, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.snd _ _ ≫ R.localSchemeToSpecStalk Y y)
    (by rw [fiberSquareLift_secondProjection]; simp only [Category.assoc]; rw [localToTower_comp_projection])

@[reassoc]
lemma localPullbackToFiber_fst_fst : localPullbackToFiber R hSR b y ≫ pullback.fst _ _ ≫ (firstProjection hSR b).f =
    pullback.fst _ _ ≫ localToTower R Y y ≫ (R.T Y).toBase j := by
  simp only [localPullbackToFiber, pullback.lift_fst_assoc, fiberSquareLift_firstProjection]

@[reassoc]
lemma localPullbackToFiber_fst_snd : localPullbackToFiber R hSR b y ≫ pullback.fst _ _ ≫ (secondProjection hSR b).f =
    pullback.snd _ _ ≫ localToTower R Y y ≫ (R.T Y).toBase j := by
  simp only [localPullbackToFiber, pullback.lift_fst_assoc, fiberSquareLift_secondProjection]

@[reassoc]
lemma localPullbackToFiber_snd : localPullbackToFiber R hSR b y ≫ pullback.snd _ _ = pullback.snd _ _ ≫ R.localSchemeToSpecStalk Y y := by
  simp only [localPullbackToFiber, pullback.lift_snd]

lemma localPullbackToFiber_comp_fiberOverStalkToVariety : localPullbackToFiber R hSR b y ≫ fiberOverStalkToVariety hSR b y =
    pullback.fst _ _ ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y := by
  show localPullbackToFiber R hSR b y ≫ pullback.fst _ _ ≫ (firstProjection hSR b).f = _
  rw [localPullbackToFiber_fst_fst, localToTower_comp_projection]

section

variable {W : Scheme.{u}} (a : W ⟶ R.localScheme Y y) (w : W ⟶ fiberOverStalk hSR b y)
  (h : a ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y = w ≫ fiberOverStalkToVariety hSR b y)

include h in
lemma localPullbackSecond_tower_condition : (a ≫ localToTower R Y y ≫ R.map b j) ≫ (R.T X).toBase j =
    (w ≫ pullback.fst _ _ ≫ (secondProjection hSR b).f) ≫ b.f := by
  have e1 : localToTower R Y y ≫ (R.T Y).toBase j ≫ b.f =
      R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y ≫ b.f := by
    rw [← Category.assoc, localToTower_comp_projection, Category.assoc]
  have e2 : (firstProjection hSR b).f ≫ b.f = (secondProjection hSR b).f ≫ b.f := fst_comp_eq_snd_comp hSR b
  have e3 : a ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y ≫ b.f =
      w ≫ pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) ≫ (firstProjection hSR b).f ≫ b.f := by
    simpa only [fiberOverStalkToVariety, Category.assoc] using h =≫ b.f
  simp only [Category.assoc, R.map_comp_projection, e1, e3, e2]

noncomputable def localPullbackSecond : W ⟶ R.localScheme Y y :=
  localLift R Y y ((R.map_isPullback_unique b j).1.lift (a ≫ localToTower R Y y ≫ R.map b j) (w ≫ pullback.fst _ _ ≫ (secondProjection hSR b).f)
    (localPullbackSecond_tower_condition R hSR b y a w h)) (w ≫ pullback.snd _ _)
    (by rw [IsPullback.lift_snd, pullback.condition, Category.assoc])

lemma localPullbackSecond_localToTower : localPullbackSecond R hSR b y a w h ≫ localToTower R Y y =
    (R.map_isPullback_unique b j).1.lift (a ≫ localToTower R Y y ≫ R.map b j) (w ≫ pullback.fst _ _ ≫ (secondProjection hSR b).f)
      (localPullbackSecond_tower_condition R hSR b y a w h) := by
  unfold localPullbackSecond
  exact localLift_localToTower R Y y _ _ _

lemma localPullbackSecond_localToSpec : localPullbackSecond R hSR b y a w h ≫ R.localSchemeToSpecStalk Y y = w ≫ pullback.snd _ _ := by
  unfold localPullbackSecond
  exact localLift_localToSpec R Y y _ _ _

lemma localPullbackSecond_localMap_condition : a ≫ R.localSchemeMap b y = localPullbackSecond R hSR b y a w h ≫ R.localSchemeMap b y := by
  apply local_hom_ext R (b.f y)
  simp only [Category.assoc]
  rw [localMap_comp_localToTower, ← Category.assoc (localPullbackSecond R hSR b y a w h),
    localPullbackSecond_localToTower, IsPullback.lift_fst]

noncomputable def localPullbackLift : W ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y) :=
  pullback.lift a (localPullbackSecond R hSR b y a w h) (localPullbackSecond_localMap_condition R hSR b y a w h)

lemma localPullbackLift_fst : localPullbackLift R hSR b y a w h ≫ pullback.fst _ _ = a := by
  unfold localPullbackLift
  exact pullback.lift_fst _ _ _

lemma localPullbackLift_snd : localPullbackLift R hSR b y a w h ≫ pullback.snd _ _ = localPullbackSecond R hSR b y a w h := by
  unfold localPullbackLift
  exact pullback.lift_snd _ _ _

attribute [local irreducible] localPullbackToFiber in
lemma localPullbackLift_comp_localPullbackToFiber : localPullbackLift R hSR b y a w h ≫ localPullbackToFiber R hSR b y = w := by
  have hA : a ≫ localToTower R Y y ≫ (R.T Y).toBase j =
      w ≫ pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) ≫ (firstProjection hSR b).f := by
    rw [localToTower_comp_projection, h]
  have hB : localPullbackSecond R hSR b y a w h ≫ localToTower R Y y ≫ (R.T Y).toBase j =
      w ≫ pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) ≫ (secondProjection hSR b).f := by
    rw [← Category.assoc (localPullbackSecond R hSR b y a w h), localPullbackSecond_localToTower, IsPullback.lift_snd]
  apply pullback.hom_ext
  · apply fiberSquare_hom_ext hSR b
    · simp only [Category.assoc]
      rw [localPullbackToFiber_fst_fst, ← Category.assoc (localPullbackLift R hSR b y a w h), localPullbackLift_fst, hA]
    · simp only [Category.assoc]
      rw [localPullbackToFiber_fst_snd, ← Category.assoc (localPullbackLift R hSR b y a w h), localPullbackLift_snd, hB]
  · simp only [Category.assoc]
    rw [localPullbackToFiber_snd, ← Category.assoc (localPullbackLift R hSR b y a w h), localPullbackLift_snd,
      localPullbackSecond_localToSpec]

end

attribute [local irreducible] localPullbackToFiber in
lemma localPullback_isPullback : IsPullback (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) (localPullbackToFiber R hSR b y)
    (R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y) (fiberOverStalkToVariety hSR b y) := by
  refine ⟨⟨(localPullbackToFiber_comp_fiberOverStalkToVariety R hSR b y).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => localPullbackLift R hSR b y s.fst s.snd s.condition)
    (fun s => localPullbackLift_fst R hSR b y s.fst s.snd s.condition)
    (fun s => localPullbackLift_comp_localPullbackToFiber R hSR b y s.fst s.snd s.condition) ?_⟩⟩
  intro s m h₁ h₂
  apply pullback.hom_ext
  · rw [h₁, localPullbackLift_fst]
  · rw [localPullbackLift_snd]
    apply local_hom_ext R y
    rw [localPullbackSecond_localToTower]
    apply towerLevel_hom_ext R b
    · rw [IsPullback.lift_fst]
      have e : (m ≫ pullback.snd _ _) ≫ R.localSchemeMap b y = s.fst ≫ R.localSchemeMap b y := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁]
      calc ((m ≫ pullback.snd _ _) ≫ localToTower R Y y) ≫ R.map b j
          = ((m ≫ pullback.snd _ _) ≫ R.localSchemeMap b y) ≫ localToTower R X (b.f y) := by
            simp only [Category.assoc]; rw [localMap_comp_localToTower]
        _ = (s.fst ≫ R.localSchemeMap b y) ≫ localToTower R X (b.f y) := by rw [e]
        _ = s.fst ≫ localToTower R Y y ≫ R.map b j := by
            simp only [Category.assoc]; rw [localMap_comp_localToTower]
    · rw [IsPullback.lift_snd]
      simp only [Category.assoc]
      rw [← localPullbackToFiber_fst_snd, ← Category.assoc m, h₂]

end

end Desingularization.FunctorialResolution.SelfFiberProduct
