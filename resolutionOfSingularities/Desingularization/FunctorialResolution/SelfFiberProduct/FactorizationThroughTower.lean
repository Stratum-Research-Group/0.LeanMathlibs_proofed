import Desingularization.FunctorialResolution.SelfFiberProduct.FiberOverStalk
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

lemma towerMap_congr {V W : Desingularization.Functorial.Variety k} (a a' : SmoothMorphism W V) (h : a.f = a'.f) (i : ℕ) : R.map a i = R.map a' i := by
  cases SmoothMorphism.ext_of_f_eq h; rfl

lemma localMapAt_localToTower {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) (ξ : V.scheme) (h : a.f w = ξ) :
    R.localSchemeMapOfEq a w ξ h ≫ localToTower R V ξ = localToTower R W w ≫ R.map a j := by
  subst h
  exact localMap_comp_localToTower R a w

section

variable (hSR : Ingredients.ReducedOfSmoothOverReduced.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme)

lemma localPullback_condition_tower : pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y) ≫ localToTower R Y y ≫ R.map b j =
    pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y) ≫ localToTower R Y y ≫ R.map b j := by
  rw [← localMap_comp_localToTower, ← Category.assoc, pullback.condition, Category.assoc]

lemma localPairMap_condition (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) :
    R.localSchemeMapOfEq (firstProjection hSR b) z y hc ≫ R.localSchemeMap b y = R.localSchemeMapOfEq (secondProjection hSR b) z y hd ≫ R.localSchemeMap b y :=
  localMapAt_fst_comp_eq_snd_comp R hSR b y (b.f y) rfl z hc hd

noncomputable def localPairMap (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) :
    R.localScheme (fiberSquare hSR b) z ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y) :=
  pullback.lift (R.localSchemeMapOfEq (firstProjection hSR b) z y hc) (R.localSchemeMapOfEq (secondProjection hSR b) z y hd)
    (localPairMap_condition R hSR b y z hc hd)

lemma localPairMap_fst (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) :
    localPairMap R hSR b y z hc hd ≫ pullback.fst _ _ = R.localSchemeMapOfEq (firstProjection hSR b) z y hc := pullback.lift_fst _ _ _

lemma localPairMap_snd (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) :
    localPairMap R hSR b y z hc hd ≫ pullback.snd _ _ = R.localSchemeMapOfEq (secondProjection hSR b) z y hd := pullback.lift_snd _ _ _

lemma comap_localPairMap_fst_eq_snd (I : (R.localScheme Y y).IdealSheafData)
    (hinv : ∀ (Z : Desingularization.Functorial.Variety k) (z : Z.scheme), R.IsGenericSingularPoint Z z → ∀ (c d : SmoothMorphism Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd))
    (z : (fiberSquare hSR b).scheme) (hc : (firstProjection hSR b).f z = y) (hd : (secondProjection hSR b).f z = y) (hz : R.IsGenericSingularPoint (fiberSquare hSR b) z) :
    (I.comap (pullback.fst _ _)).comap (localPairMap R hSR b y z hc hd) =
      (I.comap (pullback.snd _ _)).comap (localPairMap R hSR b y z hc hd) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, localPairMap_fst, localPairMap_snd]
  exact hinv _ z hz _ _ hc hd (fst_comp_eq_snd_comp hSR b)

noncomputable abbrev pointOfFiber (x : fiberOverStalk hSR b y) : (fiberSquare hSR b).scheme := pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) x

lemma firstProjection_pointOfFiber (x : fiberOverStalk hSR b y) (hx : fiberOverStalkToVariety hSR b y x = y) : (firstProjection hSR b).f (pointOfFiber hSR b y x) = y := by
  rw [fiberOverStalkToVariety, Scheme.Hom.comp_apply] at hx
  exact hx

lemma secondProjection_pointOfFiber [PerfectField k] (hy : R.IsGenericSingularPoint Y y) (x : fiberOverStalk hSR b y) (hx : fiberOverStalkToVariety hSR b y x = y) :
    (secondProjection hSR b).f (pointOfFiber hSR b y x) = y := by
  have := b.smooth
  have hfib : ∀ w : Y.scheme, b.f w = b.f y → w ⤳ y → w = y := by
    obtain ⟨hs, hm⟩ := hy
    rw [singularLocus_eq_preimage_smooth R b] at hs hm
    exact ((generic_points_preimage_iff_of_flat _ _ b.f (R.singularImage X) y).1 ⟨hs, hm⟩).2
  have e1 : (secondProjection hSR b).f (pointOfFiber hSR b y x) =
      Y.scheme.fromSpecStalk y (pullback.snd (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) x) := by
    rw [pointOfFiber, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  apply hfib
  · rw [← Scheme.Hom.comp_apply, ← fst_comp_eq_snd_comp, Scheme.Hom.comp_apply, firstProjection_pointOfFiber hSR b y x hx]
  · have hm : Y.scheme.fromSpecStalk y (pullback.snd (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) x) ∈
        Set.range (Y.scheme.fromSpecStalk y) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    rw [e1]
    exact hm

lemma generic_pointOfFiber [PerfectField k] (hy : R.IsGenericSingularPoint Y y) (x : fiberOverStalk hSR b y) (hx : fiberOverStalkToVariety hSR b y x = y)
    (hmin : ∀ x' : fiberOverStalk hSR b y, fiberOverStalkToVariety hSR b y x' = y → x' ⤳ x → x' = x) : R.IsGenericSingularPoint (fiberSquare hSR b) (pointOfFiber hSR b y x) := by
  refine generic_fiberSquare R hSR b y hy _ (firstProjection_pointOfFiber hSR b y x hx) ?_
  intro z' hz' hsp
  have h2 : (secondProjection hSR b).f z' ⤳ (secondProjection hSR b).f (pointOfFiber hSR b y x) := hsp.map (secondProjection hSR b).f.base.hom.continuous
  rw [secondProjection_pointOfFiber R hSR b y hy x hx] at h2
  obtain ⟨q, hq⟩ : (secondProjection hSR b).f z' ∈ Set.range (Y.scheme.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact h2
  obtain ⟨x', h1, -⟩ := Scheme.Pullback.exists_preimage_pullback z' q hq.symm
  have hx'x : x' ⤳ x := by
    have : pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y) x' ⤳ pointOfFiber hSR b y x := by rw [h1]; exact hsp
    exact (pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y)).isEmbedding.isInducing.specializes_iff.mp this
  have hfx' : fiberOverStalkToVariety hSR b y x' = y := by
    rw [fiberOverStalkToVariety, Scheme.Hom.comp_apply, h1]; exact hz'
  rw [← h1, hmin x' hfx' hx'x]

variable {Q : Scheme.{u}} (j0 : Q ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y)) (x : fiberOverStalk hSR b y)

lemma factorTower_lift_condition : (pullback.fst (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ≫ j0 ≫ pullback.fst _ _ ≫
      localToTower R Y y) ≫ (R.T Y).toBase j =
    (pullback.fst (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ≫ j0 ≫ localPullbackToFiber R hSR b y ≫
      pullback.fst _ _) ≫ (firstProjection hSR b).f := by
  simp only [Category.assoc]
  rw [localPullbackToFiber_fst_fst]

noncomputable def factorTower : pullback (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ⟶ (R.T (fiberSquare hSR b)).stage j :=
  (R.map_isPullback_unique (firstProjection hSR b) j).1.lift _ _ (factorTower_lift_condition R hSR b y j0 x)

lemma factorTower_projection_condition : factorTower R hSR b y j0 x ≫ (R.T (fiberSquare hSR b)).toBase j =
    (pullback.snd (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ≫
      Spec.map ((pullback.fst (secondProjection hSR b).f (Y.scheme.fromSpecStalk y)).stalkMap x)) ≫
      (fiberSquare hSR b).scheme.fromSpecStalk (pointOfFiber hSR b y x) := by
  rw [factorTower, IsPullback.lift_snd, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc (pullback.snd _ _), ← pullback.condition]
  simp only [Category.assoc]

noncomputable def factorLocal : pullback (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ⟶ R.localScheme (fiberSquare hSR b) (pointOfFiber hSR b y x) :=
  localLift R (fiberSquare hSR b) (pointOfFiber hSR b y x) (factorTower R hSR b y j0 x) _ (factorTower_projection_condition R hSR b y j0 x)

lemma factorLocal_comp_localPairMap (hc : (firstProjection hSR b).f (pointOfFiber hSR b y x) = y) (hd : (secondProjection hSR b).f (pointOfFiber hSR b y x) = y) :
    factorLocal R hSR b y j0 x ≫ localPairMap R hSR b y (pointOfFiber hSR b y x) hc hd =
      pullback.fst (j0 ≫ localPullbackToFiber R hSR b y) ((fiberOverStalk hSR b y).fromSpecStalk x) ≫ j0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, localPairMap_fst]
    apply local_hom_ext
    rw [Category.assoc, localMapAt_localToTower, factorLocal, localLift_localToTower_assoc, factorTower, IsPullback.lift_fst]
    simp only [Category.assoc]
  · rw [Category.assoc, localPairMap_snd]
    apply local_hom_ext
    rw [Category.assoc, localMapAt_localToTower, factorLocal, localLift_localToTower_assoc]
    apply towerLevel_hom_ext R b
    · rw [Category.assoc, ← R.map_comp, towerMap_congr R ((secondProjection hSR b).comp b) ((firstProjection hSR b).comp b)
        (by simp only [SmoothMorphism.comp_f]; exact (fst_comp_eq_snd_comp hSR b).symm), R.map_comp, factorTower, IsPullback.lift_fst_assoc]
      simp only [Category.assoc]
      rw [localPullback_condition_tower]
    · rw [Category.assoc, R.map_comp_projection, factorTower, IsPullback.lift_snd_assoc]
      simp only [Category.assoc]
      rw [localPullbackToFiber_fst_snd]

end

end Desingularization.FunctorialResolution.SelfFiberProduct
