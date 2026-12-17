import Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneralCoordinates
import Desingularization.FunctorialResolution.JetTubes.FieldMembership.MembershipRewriting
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

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra
attribute [local instance high] framePolySelfAction frameChartSelfAction

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

set_option synthInstance.maxHeartbeats 1600000 in
abbrev canonicalPolynomialAlgebra : Algebra (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) := inferInstance

attribute [local instance] canonicalPolynomialAlgebra

set_option synthInstance.maxHeartbeats 1600000 in
abbrev canonicalFractionFieldAlgebra : Algebra k (S.FrameChartField TA g Jm) := inferInstance

attribute [local instance high] canonicalFractionFieldAlgebra

variable [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)

abbrev canonicalRing : Subalgebra k (S.FrameChartField TA g Jm) := (S.canonicalPoint TA g Jm hu).range

private lemma baseMap_mem_canonicalRing (c : powerSubalgebra k Q.baseIdeal q) : S.canonicalBaseMap TA g Jm c ∈ S.canonicalRing TA g Jm hu := ⟨S.universalScalar c, S.canonical_point_on_base TA g Jm hu c⟩

private lemma matrixEntry_mem_canonicalRing (a b : Fin S.jetData.rank) : S.canonicalFrameMatrix TA g Jm a b ∈ S.canonicalRing TA g Jm hu :=
  ⟨S.universalFrameMatrix a b, congrArg (fun M => M a b) (S.canonical_point_on_frame_matrix TA g Jm hu)⟩

private lemma scalar_mem_canonicalRing : S.canonicalScalar TA g Jm ∈ S.canonicalRing TA g Jm hu := ⟨_, S.canonical_point_on_scalar TA g Jm hu⟩

private lemma parameter_mem_canonicalRing : S.canonicalParameter TA g Jm ∈ S.canonicalRing TA g Jm hu := ⟨MvPolynomial.X none, S.canonical_point_on_parameter TA g Jm hu⟩

private lemma coefficient_mem_canonicalRing (l : Fin S.L) : S.canonicalOffset TA g Jm l ∈ S.canonicalRing TA g Jm hu :=
  ⟨MvPolynomial.X (some (Sum.inl l)), S.canonical_point_on_offsets TA g Jm hu l⟩

private lemma coordinate_mem_canonicalRing (l : Fin S.jetData.rank) : S.canonicalCoordinate TA g Jm l ∈ S.canonicalRing TA g Jm hu :=
  ⟨S.universalFrameCoordinate l, S.canonical_point_on_frame_coordinates TA g Jm hu l⟩

private lemma det_mem_canonicalRing : (S.canonicalFrameMatrix TA g Jm).det ∈ S.canonicalRing TA g Jm hu :=
  ⟨S.universalFrameMatrix.det, (AlgHom.map_det (S.canonicalPoint TA g Jm hu) S.universalFrameMatrix).trans (congrArg Matrix.det (S.canonical_point_on_frame_matrix TA g Jm hu))⟩

def VariableImageMemCanonicalRing : Prop :=
  ∀ (z : S.FrameVariables), algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ S.canonicalRing TA g Jm hu

private lemma variableImage_mem_canonicalRing' (z : S.FrameVariables) :
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ S.canonicalRing TA g Jm hu := by
  rcases z with ⟨a, b⟩ | _ | l
  · exact S.matrixEntry_mem_canonicalRing TA g Jm hu a b
  · exact S.scalar_mem_canonicalRing TA g Jm hu
  · exact S.coefficient_mem_canonicalRing TA g Jm hu l

abbrev canonicalDenominator : S.FrameChartField TA g Jm := S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f

private lemma canonicalDenominator_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) : S.canonicalDenominator TA g Jm ≠ 0 := (S.canonical_denominator_isUnit TA g Jm hu).ne_zero

private lemma inv_canonicalDenominator_mem_canonicalRing : (S.canonicalDenominator TA g Jm)⁻¹ ∈ S.canonicalRing TA g Jm hu := by
  refine ⟨MvPolynomial.C (IsLocalization.Away.invSelf (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly), ?_⟩
  have h1 : S.canonicalPoint TA g Jm hu (MvPolynomial.C (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) =
      S.canonicalDenominator TA g Jm := S.canonical_point_on_denominator TA g Jm hu
  have h0 : (MvPolynomial.C (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly) : S.ParameterRing) *
      MvPolynomial.C (IsLocalization.Away.invSelf (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : S.canonicalPoint TA g Jm hu (MvPolynomial.C (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) *
      S.canonicalPoint TA g Jm hu (MvPolynomial.C (IsLocalization.Away.invSelf (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) = 1 :=
    (map_mul (S.canonicalPoint TA g Jm hu) _ _).symm.trans ((congrArg (S.canonicalPoint TA g Jm hu) h0).trans (map_one _))
  have h3 : S.canonicalDenominator TA g Jm *
      S.canonicalPoint TA g Jm hu (MvPolynomial.C (IsLocalization.Away.invSelf (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) = 1 :=
    (congrArg (· * S.canonicalPoint TA g Jm hu (MvPolynomial.C (IsLocalization.Away.invSelf
      (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly))) h1).symm.trans h2
  exact (eq_inv_of_mul_eq_one_right h3)

private lemma scalar_mul_det_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) : S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det ≠ 0 :=
  left_ne_zero_of_mul (S.canonicalDenominator_ne_zero TA g Jm hu)

private lemma baseMap_f_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) : S.canonicalBaseMap TA g Jm S.f ≠ 0 := right_ne_zero_of_mul (S.canonicalDenominator_ne_zero TA g Jm hu)

def InvBaseMapFMemCanonicalRing : Prop :=
  (S.canonicalBaseMap TA g Jm S.f)⁻¹ ∈ S.canonicalRing TA g Jm hu

private lemma inv_baseMap_f_mem_canonicalRing' :
    (S.canonicalBaseMap TA g Jm S.f)⁻¹ ∈ S.canonicalRing TA g Jm hu := by
  exact FieldMembership.mem_of_eq_mem (FieldMembership.inv_eq_inv_mul_mul _ _ (S.scalar_mul_det_ne_zero TA g Jm hu))
    (mul_mem (S.inv_canonicalDenominator_mem_canonicalRing TA g Jm hu) (mul_mem (S.scalar_mem_canonicalRing TA g Jm hu) (S.det_mem_canonicalRing TA g Jm hu)))

private lemma inv_det_mul_scalar_mem_canonicalRing : ((S.canonicalFrameMatrix TA g Jm).det * S.canonicalScalar TA g Jm)⁻¹ ∈ S.canonicalRing TA g Jm hu := by
  exact FieldMembership.mem_of_eq_mem (FieldMembership.inv_mul_eq_inv_mul_mul_mul _ _ _ (S.baseMap_f_ne_zero TA g Jm hu))
    (mul_mem (S.inv_canonicalDenominator_mem_canonicalRing TA g Jm hu) (S.baseMap_mem_canonicalRing TA g Jm hu S.f))

private lemma algebraMap_detl_eq_det_mul_scalar : algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))) =
      (S.canonicalFrameMatrix TA g Jm).det * S.canonicalScalar TA g Jm := by
  let ψ : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm) →+* S.FrameChartField TA g Jm :=
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm))
  have hM : ψ.mapMatrix (Matrix.of fun a b : Fin S.jetData.rank =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))) = S.canonicalFrameMatrix TA g Jm := by
    ext a b; rfl
  show ψ ((Matrix.of fun a b : Fin S.jetData.rank =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))).det * MvPolynomial.X (Sum.inr (Sum.inl ()))) = _
  exact (map_mul ψ _ _).trans (congrArg₂ (· * ·) ((RingHom.map_det ψ _).trans (congrArg Matrix.det hM)) rfl)

def InvDetlMemCanonicalRing : Prop :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ S.canonicalRing TA g Jm hu

private lemma inv_detl_mem_canonicalRing' :
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ S.canonicalRing TA g Jm hu :=
  (congrArg (fun x => x⁻¹ ∈ S.canonicalRing TA g Jm hu) (S.algebraMap_detl_eq_det_mul_scalar TA g Jm)).mpr (S.inv_det_mul_scalar_mem_canonicalRing TA g Jm hu)

def BaseAlgebraImageMemCanonicalRing : Prop :=
  ∀ (p : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank), ((S.tubeToFraction TA g Jm).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))) p ∈ S.canonicalRing TA g Jm hu

private lemma baseAlgebra_image_mem_canonicalRing' (p : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) :
    ((S.tubeToFraction TA g Jm).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))) p ∈ S.canonicalRing TA g Jm hu := by
  refine FieldMembership.mvPolynomial_map_mem_subalgebra _ _ (fun c => S.baseMap_mem_canonicalRing TA g Jm hu c) (fun v => ?_) p
  rcases v with _ | l
  · have e : ((S.tubeToFraction TA g Jm).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))) (MvPolynomial.X none) =
        S.canonicalParameter TA g Jm :=
      congrArg (fun e => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.toFrameChartAlgebra TA g Jm e)) TA.embeddingData_parameter.symm
    exact FieldMembership.mem_of_eq_mem e (S.parameter_mem_canonicalRing TA g Jm hu)
  · exact S.coordinate_mem_canonicalRing TA g Jm hu l

abbrev canonicalMonomial : S.FrameChartField TA g Jm :=
  S.tubeToFraction TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some i) * MvPolynomial.X (some j)))

private lemma isUnit_canonicalMonomial : IsUnit (S.canonicalMonomial TA g Jm) :=
  (IsLocalization.Away.algebraMap_isUnit (S := S.TubeRing i j)
    (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)).map (S.tubeToFraction TA g Jm)

def CanonicalMonomialNeZero : Prop :=
  S.canonicalMonomial TA g Jm ≠ 0

private lemma canonicalMonomial_ne_zero' :
    S.canonicalMonomial TA g Jm ≠ 0 := (S.isUnit_canonicalMonomial TA g Jm).ne_zero

def InvCanonicalMonomialMemRange : Prop :=
  (S.canonicalMonomial TA g Jm)⁻¹ ∈ (S.frameChartToField TA g Jm).range

private lemma inv_canonicalMonomial_mem_range' :
    (S.canonicalMonomial TA g Jm)⁻¹ ∈ (S.frameChartToField TA g Jm).range := by
  refine (isUnit_iff_exists_inv.1 (IsLocalization.Away.algebraMap_isUnit (S := S.TubeRing i j)
    (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))).elim fun v hv => ?_
  refine ⟨S.toFrameChartAlgebra TA g Jm v, ?_⟩
  have h2 : S.canonicalMonomial TA g Jm * S.tubeToFraction TA g Jm v = 1 :=
    (map_mul (S.tubeToFraction TA g Jm) _ _).symm.trans ((congrArg (S.tubeToFraction TA g Jm) hv).trans (map_one _))
  exact (eq_inv_of_mul_eq_one_right h2)

def CanonicalMonomialMemCanonicalRing : Prop :=
  S.canonicalMonomial TA g Jm ∈ S.canonicalRing TA g Jm hu

private lemma canonicalMonomial_mem_canonicalRing' :
    S.canonicalMonomial TA g Jm ∈ S.canonicalRing TA g Jm hu := S.baseAlgebra_image_mem_canonicalRing' TA g Jm hu _

private lemma toChartBase_injective : Function.Injective (S.toFrameChartAlgebra TA g Jm) := by
  haveI := S.tubeChartRing_isDomain (i := i) (j := j)
  haveI : IsIntegrallyClosed (S.TubeRing i j) := IntegrallyClosedCharts.isIntegrallyClosed_of_etale_over_polynomial _ TA.embeddingData.etale_coordinates
  have he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := mul_ne_zero (S.tubeChartRing_parameter_ne_zero TA) (S.canonical_delta_ne_zero TA g Jm)
  have hD1 := (S.blowupChart_isDomain_integrallyClosed TA g Jm he).1
  haveI : IsDomain (S.TubeChartAlgebra TA g Jm) := hD1
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors (S.scale_det_ne_zero (S.TubeChartAlgebra TA g Jm))
  exact (IsLocalization.injective (S.FrameChartAlgebra TA g Jm) hM).comp
    ((MvPolynomial.C_injective _ _).comp (S.blowupChart_algebraMap_injective TA g Jm he))

private lemma parameter_mul_delta_ne_zero : S.tubeToFraction TA g Jm (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) ≠ 0 := by
  haveI := S.tubeChartRing_isDomain (i := i) (j := j)
  have he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := mul_ne_zero (S.tubeChartRing_parameter_ne_zero TA) (S.canonical_delta_ne_zero TA g Jm)
  intro h0
  exact he (S.toChartBase_injective TA g Jm (IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
    (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))

def IsFracCanonicalRing : Prop :=
  Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (S.canonicalRing TA g Jm hu)

private lemma isFrac_canonicalRing' :
    Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (S.canonicalRing TA g Jm hu) := by
  set F := IntermediateField.adjoin k (S.canonicalRing TA g Jm hu : Set (S.FrameChartField TA g Jm))
  have hR : ∀ x ∈ S.canonicalRing TA g Jm hu, x ∈ F := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hE : ∀ e : S.TubeRing i j, S.tubeToFraction TA g Jm e ∈ F :=
    FieldMembership.away_map_mem_intermediateField _ (S.tubeToFraction TA g Jm) F (fun p => hR _ (S.baseAlgebra_image_mem_canonicalRing' TA g Jm hu p)) (S.canonicalMonomial_ne_zero' TA g Jm)
  have hB1 : ∀ b : S.TubeChartAlgebra TA g Jm, ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
      ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp MvPolynomial.C)) b ∈ F :=
    FieldMembership.subalgebra_map_mem_intermediateField (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) _ F (fun e => hE e) (S.parameter_mul_delta_ne_zero TA g Jm)
  have hP : ∀ p : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm), ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
      (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm))) p ∈ F := by
    exact FieldMembership.mvPolynomial_map_mem_intermediateField _ F (fun b => hB1 b) (fun z => hR _ (S.variableImage_mem_canonicalRing' TA g Jm hu z))
  have hdl : algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
      (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))) ≠ 0 := by
    exact fun h0 => S.scalar_mul_det_ne_zero TA g Jm hu ((mul_comm _ _).trans ((S.algebraMap_detl_eq_det_mul_scalar TA g Jm).symm.trans h0))
  have hB2 : ∀ b : S.FrameChartAlgebra TA g Jm, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b ∈ F :=
    FieldMembership.away_map_mem_intermediateField _ (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) F (fun p => hP p) hdl
  exact FieldMembership.isFrac_of_adjoin_eq_top (FieldMembership.mem_intermediateField_of_fractionRing (B := S.FrameChartAlgebra TA g Jm) F hB2)

private lemma algebraMap_comp_mem_chartRing (w : S.FrameChartAlgebra TA g Jm) {R : Type*} [CommRing R] (φ : R →+* S.FrameChartAlgebra TA g Jm) (x : R) :
    ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp φ) x ∈ S.chartRing TA g Jm w :=
  AwayCovers.le_away _ _ ⟨φ x, rfl⟩

private lemma algebraMap_mem_chartRing (w b : S.FrameChartAlgebra TA g Jm) : algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b ∈ S.chartRing TA g Jm w :=
  AwayCovers.le_away _ _ ⟨b, rfl⟩

private lemma inv_det_mul_scalar_mem_range : ((S.canonicalFrameMatrix TA g Jm).det * S.canonicalScalar TA g Jm)⁻¹ ∈ (S.frameChartToField TA g Jm).range := by
  refine (isUnit_iff_exists_inv.1
    (IsLocalization.Away.algebraMap_isUnit (S := S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)))).elim fun v hv => ?_
  refine ⟨v, ?_⟩
  have h2 : ((S.canonicalFrameMatrix TA g Jm).det * S.canonicalScalar TA g Jm) * algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) v = 1 :=
    (congrArg (· * algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) v) (S.algebraMap_detl_eq_det_mul_scalar TA g Jm)).symm.trans
      ((map_mul (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) _ _).symm.trans
        ((congrArg (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) hv).trans (map_one _)))
  exact eq_inv_of_mul_eq_one_right h2

private lemma frame_denominator_eq_canonicalDenominator : S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu)
    (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly) = S.canonicalDenominator TA g Jm :=
  (IsLocalization.Away.lift_eq _ _ _).trans ((RingHom.congr_fun (S.framePolyEval_canonical_eq TA g Jm) _).trans (S.frame_denominator_evaluates TA g Jm))

def CanonicalRingLeOfInvMem : Prop :=
  ∀ w : S.FrameChartAlgebra TA g Jm,
    (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w → S.canonicalRing TA g Jm hu ≤ S.chartRing TA g Jm w

private lemma canonicalRing_le_of_inv_mem' (w : S.FrameChartAlgebra TA g Jm) (hf : (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w) :
    S.canonicalRing TA g Jm hu ≤ S.chartRing TA g Jm w := by
  have hE : (S.canonicalDenominator TA g Jm)⁻¹ ∈ S.chartRing TA g Jm w :=
    FieldMembership.mem_of_eq_mem (FieldMembership.inv_mul_mul_eq _ _ _) (mul_mem (AwayCovers.le_away _ _ (S.inv_det_mul_scalar_mem_range TA g Jm)) hf)
  have hfP : ∀ p, S.framePolyEval (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) p ∈ S.chartRing TA g Jm w := by
    intro p
    refine FieldMembership.mvPolynomial_map_mem_subalgebra _ _ (fun c => FieldMembership.mem_of_eq_mem
        ((RingHom.congr_fun (S.framePolyEval_canonical_eq TA g Jm) _).trans (S.frame_eval_constants TA g Jm c))
        (S.algebraMap_comp_mem_chartRing TA g Jm w _ c)) (fun o => ?_) p
    rcases o with _ | ⟨a, b⟩
    · exact FieldMembership.mem_of_eq_mem ((RingHom.congr_fun (S.framePolyEval_canonical_eq TA g Jm) _).trans (S.frame_eval_scalar TA g Jm))
        (S.algebraMap_mem_chartRing TA g Jm w (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))))
    · exact FieldMembership.mem_of_eq_mem ((RingHom.congr_fun (S.framePolyEval_canonical_eq TA g Jm) _).trans (S.frame_eval_matrix_entries TA g Jm a b))
        (S.algebraMap_mem_chartRing TA g Jm w (S.frameVariable TA g Jm (Sum.inl (a, b))))
  have hfr : ∀ z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f,
      S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) z ∈ S.chartRing TA g Jm w :=
    FieldMembership.away_map_mem_subalgebra S.frameDenominatorPoly (S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu)) _
      (fun p => FieldMembership.mem_of_eq_mem (IsLocalization.Away.lift_eq _ _ _) (hfP p))
      (FieldMembership.mem_of_eq_mem (congrArg (·⁻¹) (S.frame_denominator_eq_canonicalDenominator TA g Jm hu)) hE)
      (fun h0 => S.canonicalDenominator_ne_zero TA g Jm hu ((S.frame_denominator_eq_canonicalDenominator TA g Jm hu).symm.trans h0))
  rintro _ ⟨x, rfl⟩
  refine FieldMembership.mvPolynomial_map_mem_subalgebra (S.canonicalPoint TA g Jm hu : S.ParameterRing →+* S.FrameChartField TA g Jm) _
    (fun z => FieldMembership.mem_of_eq_mem (S.canonical_point_on_frame_ring TA g Jm hu z) (hfr z)) (fun v => ?_) x
  rcases v with _ | l | b
  · exact FieldMembership.mem_of_eq_mem (S.canonical_point_on_parameter TA g Jm hu) (S.algebraMap_mem_chartRing TA g Jm w _)
  · exact FieldMembership.mem_of_eq_mem (S.canonical_point_on_offsets TA g Jm hu l) (S.algebraMap_mem_chartRing TA g Jm w _)
  · exact FieldMembership.mem_of_eq_mem (S.canonical_point_on_coordinates TA g Jm hu b)
      (show ∑ l, S.canonicalCoordinate TA g Jm l * S.canonicalFrameMatrix TA g Jm l b ∈ S.chartRing TA g Jm w from
        Subalgebra.sum_mem _ fun l _ => mul_mem (S.algebraMap_mem_chartRing TA g Jm w _) (S.algebraMap_mem_chartRing TA g Jm w _))

theorem variableImage_mem_canonicalRing : S.VariableImageMemCanonicalRing TA g Jm hu := S.variableImage_mem_canonicalRing' TA g Jm hu

theorem inv_baseMap_f_mem_canonicalRing : S.InvBaseMapFMemCanonicalRing TA g Jm hu := S.inv_baseMap_f_mem_canonicalRing' TA g Jm hu

theorem inv_detl_mem_canonicalRing : S.InvDetlMemCanonicalRing TA g Jm hu := S.inv_detl_mem_canonicalRing' TA g Jm hu

theorem baseAlgebra_image_mem_canonicalRing : S.BaseAlgebraImageMemCanonicalRing TA g Jm hu := S.baseAlgebra_image_mem_canonicalRing' TA g Jm hu

theorem canonicalMonomial_ne_zero : S.CanonicalMonomialNeZero TA g Jm := S.canonicalMonomial_ne_zero' TA g Jm

theorem inv_canonicalMonomial_mem_range : S.InvCanonicalMonomialMemRange TA g Jm := S.inv_canonicalMonomial_mem_range' TA g Jm

theorem canonicalMonomial_mem_canonicalRing : S.CanonicalMonomialMemCanonicalRing TA g Jm hu := S.canonicalMonomial_mem_canonicalRing' TA g Jm hu

theorem isFrac_canonicalRing : S.IsFracCanonicalRing TA g Jm hu := S.isFrac_canonicalRing' TA g Jm hu

theorem canonicalRing_le_of_inv_mem : S.CanonicalRingLeOfInvMem TA g Jm hu := S.canonicalRing_le_of_inv_mem' TA g Jm hu

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
