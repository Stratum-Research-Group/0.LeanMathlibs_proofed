import Desingularization.FunctorialResolution.JetTubes.JetSetup.CanonicalPoints
import Desingularization.FunctorialResolution.JetTubes.FieldMembership.PolynomialMapInjectivity
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

private lemma tubeRing_algebraMap_injective :
    Function.Injective (algebraMap (Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) :=
  IsLocalization.injective (S.TubeRing i j)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (MvPolynomial.X_ne_zero (some i)) (MvPolynomial.X_ne_zero (some j))))

private lemma tubeRing_isDomain : IsDomain (S.TubeRing i j) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (MvPolynomial.X_ne_zero (some i)) (MvPolynomial.X_ne_zero (some j))))

private lemma chartDenominator_ne_zero (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) :
    TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := by
  have := tubeRing_isDomain S (i := i) (j := j)
  refine mul_ne_zero ?_ hδ
  rw [TA.embeddingData_parameter]
  intro h
  exact MvPolynomial.X_ne_zero none ((map_eq_zero_iff _ (tubeRing_algebraMap_injective S)).1 h)

private lemma frameDeterminant_ne_zero (R : Type u) [CommRing R] [IsDomain R] : S.frameDeterminant R ≠ 0 := by
  unfold JetSetup.frameDeterminant
  refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero _)
  intro h
  have h' := congrArg (MvPolynomial.eval (Sum.elim
    (fun p : Fin S.jetData.rank × Fin S.jetData.rank => if p.1 = p.2 then (1 : R) else 0) (fun _ => 1))) h
  rw [RingHom.map_det, map_zero] at h'
  have hM : (MvPolynomial.eval (Sum.elim
      (fun p : Fin S.jetData.rank × Fin S.jetData.rank => if p.1 = p.2 then (1 : R) else 0) (fun _ => 1))).mapMatrix
      (Matrix.of fun a b => (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables R)) = 1 := by
    ext a b
    simp [Matrix.one_apply]
  rw [hM, Matrix.det_one] at h'
  exact one_ne_zero h'

private lemma fractionField_comp_injective (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) : Function.Injective ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm))) := by
  have := tubeRing_isDomain S (i := i) (j := j)
  have hne := chartDenominator_ne_zero S TA g Jm hδ
  have : IsDomain (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have : IsDomain (S.TubeChartAlgebra TA g Jm) := inferInstance
  refine (IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp ?_
  exact IsLocalization.injective (S.FrameChartAlgebra TA g Jm)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (frameDeterminant_ne_zero S (S.TubeChartAlgebra TA g Jm)))

private lemma baseAlgebra_comp_injective (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) : Function.Injective ((algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm)).comp
    (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))) := by
  have := tubeRing_isDomain S (i := i) (j := j)
  have hne := chartDenominator_ne_zero S TA g Jm hδ
  have h₀ : Function.Injective (algebraMap (S.TubeRing i j)
      (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have h₁ : Function.Injective (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm)) :=
    fun a b hab => h₀ (congrArg Subtype.val hab)
  exact h₁.comp (tubeRing_algebraMap_injective S)

private lemma canonicalPolynomialMap_C (c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) : S.framePolyToField TA g Jm (MvPolynomial.C c) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)
      (MvPolynomial.C (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) c)))) := by
  unfold JetSetup.framePolyToField
  exact MvPolynomial.eval₂Hom_C _ _ _

private lemma canonicalPolynomialMap_X (z : S.FrameVariables) : S.framePolyToField TA g Jm (MvPolynomial.X z) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)
      (MvPolynomial.X z)) := by
  unfold JetSetup.framePolyToField
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem canonicalPolynomialMap_injective (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) : Function.Injective (S.framePolyToField TA g Jm) := by
  exact FieldMembership.injective_of_mvPolynomial_map _ (baseAlgebra_comp_injective S TA g Jm hδ) _
    (fractionField_comp_injective S TA g Jm hδ) _ (canonicalPolynomialMap_C S TA g Jm) (canonicalPolynomialMap_X S TA g Jm)

private theorem canonicalPolynomialLocalization_injective (hu : S.FrameDenominatorIsUnit TA g Jm) (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) : Function.Injective (S.frameLocalizationToField TA g Jm hu) := by
  have hg := canonicalPolynomialMap_injective S TA g Jm hδ
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers S.frameDenominatorInPoly) z
  have h₁ : S.framePolyToField TA g Jm a = S.framePolyToField TA g Jm s * 0 :=
    (IsLocalization.lift_mk'_spec _ _ _ _).1 hz
  rw [mul_zero] at h₁
  rw [hg (h₁.trans (map_zero _).symm)]
  exact IsLocalization.mk'_zero _

section

attribute [local instance] algebraTubeChartAlgebra algebraFrameChartAlgebra

def CanonicalPointInjective : Prop :=
  ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (_hδ : TA.embeddingData.jacobianDet g Jm ≠ 0), Function.Injective (S.canonicalPoint TA g Jm hu)

private theorem canonicalPoint_injective' (hu : S.FrameDenominatorIsUnit TA g Jm) (hδ : TA.embeddingData.jacobianDet g Jm ≠ 0) :
    Function.Injective (S.canonicalPoint TA g Jm hu) := by
  have hc : Function.Injective S.coordinateRingToFrameLocalization := coordinate_ring_to_frame_localization_injective S
  have hl := canonicalPolynomialLocalization_injective S TA g Jm hu hδ
  intro x y hxy
  exact hc (hl ((canonical_point_factors S TA g Jm hu x).symm.trans (hxy.trans (canonical_point_factors S TA g Jm hu y))))

theorem canonicalPoint_injective : S.CanonicalPointInjective TA g Jm := by
  intro hu hδ
  exact canonicalPoint_injective' S TA g Jm hu hδ

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
