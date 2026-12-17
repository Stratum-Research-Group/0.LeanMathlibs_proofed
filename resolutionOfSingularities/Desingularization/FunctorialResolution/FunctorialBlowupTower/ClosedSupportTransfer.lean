import Desingularization.FunctorialResolution.LocalChoice.ReductionToLocalConditions
import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.FunctorialBlowupTower.SingularLocusOfStages
import Desingularization.FunctorialResolution.BlowupsAwayFromSupport
import Desingularization.FunctorialResolution.Ingredients.RegularityAlongSmoothMaps
import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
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

namespace Desingularization.FunctorialResolution

lemma regular_of_isIso {S T : Scheme.{u}} (e : S ⟶ T) [IsIso e]
    (hT : ∀ t : T, IsRegularLocalRing (T.presheaf.stalk t)) (s : S) : IsRegularLocalRing (S.presheaf.stalk s) := by
  haveI := hT (e s)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap s)).commRingCatIsoToRingEquiv

lemma regular_of_isBlowup_of_isBlowup {X B₁ B₂ : Scheme.{u}} {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π₁ I) (h₂ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π₂ I)
    (hreg : ∀ b : B₁, IsRegularLocalRing (B₁.presheaf.stalk b)) (b : B₂) :
    IsRegularLocalRing (B₂.presheaf.stalk b) := by
  obtain ⟨e, -⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (π₁ := π₁) (π₂ := π₂) h₁ h₂
  exact regular_of_isIso e.inv hreg b

namespace FunctorialBlowupTower

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma closed_fiber_point [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme)
    (hy : R.IsGenericSingularPoint Y y) (hξ : R.IsGenericSingularPoint X (b.f y)) (q : Spec (Y.scheme.presheaf.stalk y))
    (hq : Spec.map (b.f.stalkMap y) q = closedPoint (X.scheme.presheaf.stalk (b.f y))) :
    q = closedPoint (Y.scheme.presheaf.stalk y) := by
  have hspec : Y.scheme.fromSpecStalk y q ⤳ y := by
    have hmem : Y.scheme.fromSpecStalk y q ∈ Set.range (Y.scheme.fromSpecStalk y) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    exact hmem
  have hmap : b.f (Y.scheme.fromSpecStalk y q) = b.f y := by
    have h1 : (Spec.map (b.f.stalkMap y) ≫ X.scheme.fromSpecStalk (b.f y)) q =
        (Y.scheme.fromSpecStalk y ≫ b.f) q := by
      rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq, Scheme.fromSpecStalk_closedPoint] at h1
    exact h1.symm
  have hsing : Y.scheme.fromSpecStalk y q ∈ R.singularImage Y := by
    rw [singularLocus_eq_preimage R hRS b]
    show b.f (Y.scheme.fromSpecStalk y q) ∈ R.singularImage X
    rw [hmap]
    exact hξ.1
  have heq : Y.scheme.fromSpecStalk y q = y := hy.2 _ hsing hspec
  apply (Y.scheme.fromSpecStalk y).isEmbedding.injective
  rw [Scheme.fromSpecStalk_closedPoint]
  exact heq

lemma localToSpec_localMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) :
    R.localSchemeMap a w ≫ R.localSchemeToSpecStalk V (a.f w) = R.localSchemeToSpecStalk W w ≫ Spec.map (a.f.stalkMap w) := by
  unfold FunctorialBlowupTower.localSchemeMap FunctorialBlowupTower.localSchemeToSpecStalk
  exact pullback.lift_snd _ _ _

lemma closed_support_ascends [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme)
    (hb : b.f y = ξ) (hy : R.IsGenericSingularPoint Y y) (hξ : R.IsGenericSingularPoint X ξ) (J : (R.localScheme X ξ).IdealSheafData)
    (hJ : (J.support : Set (R.localScheme X ξ)) ⊆ R.localSchemeToSpecStalk X ξ ⁻¹' {closedPoint (X.scheme.presheaf.stalk ξ)}) :
    ((J.comap (R.localSchemeMapOfEq b y ξ hb)).support : Set (R.localScheme Y y)) ⊆
      R.localSchemeToSpecStalk Y y ⁻¹' {closedPoint (Y.scheme.presheaf.stalk y)} := by
  subst hb
  intro z hz
  have hz' : R.localSchemeMap b y z ∈ (J.support : Set (R.localScheme X (b.f y))) := by
    have hz₁ := hz
    rw [Scheme.IdealSheafData.support_comap] at hz₁
    exact hz₁
  have h1 : R.localSchemeToSpecStalk X (b.f y) (R.localSchemeMap b y z) =
      closedPoint (X.scheme.presheaf.stalk (b.f y)) := hJ hz'
  have h2 : R.localSchemeToSpecStalk X (b.f y) (R.localSchemeMap b y z) =
      Spec.map (b.f.stalkMap y) (R.localSchemeToSpecStalk Y y z) := by
    rw [← Scheme.Hom.comp_apply, localToSpec_localMap, Scheme.Hom.comp_apply]
  rw [h2] at h1
  exact R.closed_fiber_point hRS b y hy hξ _ h1

lemma closed_support_descends {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme)
    (hb : b.f y = ξ) (J : (R.localScheme X ξ).IdealSheafData)
    (hJ : ((J.comap (R.localSchemeMapOfEq b y ξ hb)).support : Set (R.localScheme Y y)) ⊆
      R.localSchemeToSpecStalk Y y ⁻¹' {closedPoint (Y.scheme.presheaf.stalk y)}) :
    (J.support : Set (R.localScheme X ξ)) ⊆ R.localSchemeToSpecStalk X ξ ⁻¹' {closedPoint (X.scheme.presheaf.stalk ξ)} := by
  subst hb
  intro x hx
  obtain ⟨z, rfl⟩ := (R.surjective_localMap b y).surj x
  have hz : z ∈ ((J.comap (R.localSchemeMapOfEq b y (b.f y) rfl)).support : Set (R.localScheme Y y)) := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  have h1 : R.localSchemeToSpecStalk Y y z = closedPoint (Y.scheme.presheaf.stalk y) := hJ hz
  show R.localSchemeToSpecStalk X (b.f y) (R.localSchemeMap b y z) = closedPoint (X.scheme.presheaf.stalk (b.f y))
  rw [← Scheme.Hom.comp_apply, localToSpec_localMap, Scheme.Hom.comp_apply, h1]
  exact AlgebraicGeometry.Spec_closedPoint

end FunctorialBlowupTower

end Desingularization.FunctorialResolution
