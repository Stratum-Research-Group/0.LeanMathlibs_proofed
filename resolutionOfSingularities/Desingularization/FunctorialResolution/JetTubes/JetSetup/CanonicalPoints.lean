import Desingularization.FunctorialResolution.JetTubes.FieldMembership.LocalizationsAndSmoothness
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedCharts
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

abbrev frameDenominatorPoly : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) :=
  (MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
    (Matrix.of fun a b : Fin S.jetData.rank =>
      (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
    MvPolynomial.C S.f

abbrev FrameVariablePolyRing : Type u := MvPolynomial S.FrameVariables (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)

def framePolyToVariables : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* S.FrameVariablePolyRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (fun o => match o with
    | none => MvPolynomial.X (Sum.inr (Sum.inl ()))
    | some (a, b) => MvPolynomial.X (Sum.inl (a, b)))

abbrev frameDenominatorInPoly : S.FrameVariablePolyRing := S.framePolyToVariables S.frameDenominatorPoly

abbrev FrameVariableLocalization : Type u := Localization.Away S.frameDenominatorInPoly

def frameRingToFrameLocalization : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.FrameVariableLocalization :=
  IsLocalization.Away.lift S.frameDenominatorPoly (g := (algebraMap S.FrameVariablePolyRing S.FrameVariableLocalization).comp S.framePolyToVariables)
    (IsLocalization.Away.algebraMap_isUnit S.frameDenominatorInPoly)

def coordinateRingToFrameLocalization : S.ParameterRing →+* S.FrameVariableLocalization :=
  MvPolynomial.eval₂Hom S.frameRingToFrameLocalization (fun o => match o with
    | none => algebraMap S.FrameVariablePolyRing S.FrameVariableLocalization (MvPolynomial.C (MvPolynomial.X none))
    | some (Sum.inl l) => algebraMap S.FrameVariablePolyRing S.FrameVariableLocalization (MvPolynomial.X (Sum.inr (Sum.inr l)))
    | some (Sum.inr b) => algebraMap S.FrameVariablePolyRing S.FrameVariableLocalization
        (∑ l, MvPolynomial.C (MvPolynomial.X (some l)) * MvPolynomial.X (Sum.inl (l, b))))

def tubeBaseToCoordinateRing : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank →+* S.ParameterRing :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.ParameterRing).comp
      (algebraMap (powerSubalgebra k Q.baseIdeal q) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)))
    (fun o => match o with
      | none => MvPolynomial.X none
      | some l => S.universalFrameCoordinate l)

def framePolyToCoordinateRing : S.FrameVariablePolyRing →+* S.ParameterRing :=
  MvPolynomial.eval₂Hom S.tubeBaseToCoordinateRing (fun z => match z with
    | Sum.inl (a, b) => S.universalFrameMatrix a b
    | Sum.inr (Sum.inl ()) => S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
        (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none))
    | Sum.inr (Sum.inr l) => MvPolynomial.X (some (Sum.inl l)))

private theorem framePolyToCoordinateRing_comp : S.framePolyToCoordinateRing.comp S.framePolyToVariables = (MvPolynomial.C : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.ParameterRing).comp
    (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, framePolyToVariables, framePolyToCoordinateRing, tubeBaseToCoordinateRing,
      MvPolynomial.eval₂Hom_C]
    rw [IsScalarTower.algebraMap_apply (powerSubalgebra k Q.baseIdeal q) (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f), MvPolynomial.algebraMap_eq]
  · rcases o with _ | ⟨a, b⟩
    · simp only [RingHom.comp_apply, framePolyToVariables, framePolyToCoordinateRing, MvPolynomial.eval₂Hom_X']
    · simp only [RingHom.comp_apply, framePolyToVariables, framePolyToCoordinateRing, MvPolynomial.eval₂Hom_X',
        universalFrameMatrix, Matrix.of_apply]

private theorem framePolyToCoordinateRing_isUnit : IsUnit (S.framePolyToCoordinateRing S.frameDenominatorInPoly) := by
  have h := RingHom.congr_fun S.framePolyToCoordinateRing_comp S.frameDenominatorPoly
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  show IsUnit (S.framePolyToCoordinateRing (S.framePolyToVariables S.frameDenominatorPoly))
  rw [h]
  exact (IsLocalization.Away.algebraMap_isUnit S.frameDenominatorPoly).map _

def frameLocalizationToCoordinateRing : S.FrameVariableLocalization →+* S.ParameterRing := IsLocalization.Away.lift S.frameDenominatorInPoly S.framePolyToCoordinateRing_isUnit

private theorem frameLocalizationToCoordinateRing_comp : S.frameLocalizationToCoordinateRing.comp S.coordinateRingToFrameLocalization = RingHom.id S.ParameterRing := by
  have key : S.frameLocalizationToCoordinateRing.comp S.frameRingToFrameLocalization =
      (MvPolynomial.C : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.ParameterRing) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers S.frameDenominatorPoly)
    rw [RingHom.comp_assoc, frameRingToFrameLocalization, IsLocalization.Away.lift_comp, ← RingHom.comp_assoc,
      frameLocalizationToCoordinateRing, IsLocalization.Away.lift_comp, framePolyToCoordinateRing_comp]
  refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
  · rw [RingHom.comp_apply, RingHom.id_apply, coordinateRingToFrameLocalization, MvPolynomial.eval₂Hom_C]
    exact RingHom.congr_fun key z
  · rw [RingHom.comp_apply, RingHom.id_apply, coordinateRingToFrameLocalization, MvPolynomial.eval₂Hom_X']
    rcases o with _ | (l | b)
    · simp only [frameLocalizationToCoordinateRing, IsLocalization.Away.lift_eq, framePolyToCoordinateRing,
        MvPolynomial.eval₂Hom_C, tubeBaseToCoordinateRing, MvPolynomial.eval₂Hom_X']
    · simp only [frameLocalizationToCoordinateRing, IsLocalization.Away.lift_eq, framePolyToCoordinateRing,
        MvPolynomial.eval₂Hom_X']
    · simp only [frameLocalizationToCoordinateRing, IsLocalization.Away.lift_eq, framePolyToCoordinateRing, map_sum,
        map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', tubeBaseToCoordinateRing]
      change Matrix.vecMul (Matrix.vecMul (fun j => (MvPolynomial.X (some (Sum.inr j)) : S.ParameterRing))
        S.universalFrameMatrix⁻¹) S.universalFrameMatrix b = _
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ S.isUnit_det_universalFrameMatrix, Matrix.vecMul_one]

private theorem coordinateRingToFrameLocalization_injective : Function.Injective S.coordinateRingToFrameLocalization := by
  refine Function.LeftInverse.injective (g := S.frameLocalizationToCoordinateRing) (fun x => ?_)
  rw [← RingHom.comp_apply, S.frameLocalizationToCoordinateRing_comp, RingHom.id_apply]

def CoordinateRingToFrameLocalizationInjective : Prop := Function.Injective S.coordinateRingToFrameLocalization
theorem coordinate_ring_to_frame_localization_injective : S.CoordinateRingToFrameLocalizationInjective := by
  exact S.coordinateRingToFrameLocalization_injective

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev canonicalBaseMap : powerSubalgebra k Q.baseIdeal q →+* S.FrameChartField TA g Jm :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp ((S.toFrameChartAlgebra TA g Jm).comp
    ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C))

private theorem canonicalBaseMap_algebraMap (c : k) : S.canonicalBaseMap TA g Jm (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (S.FrameChartField TA g Jm) c := by
  rw [IsScalarTower.algebraMap_apply k (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)]
  rfl

def CanonicalBaseMapCommutes : Prop := ∀ (c : k), S.canonicalBaseMap TA g Jm (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (S.FrameChartField TA g Jm) c
theorem canonical_base_map_commutes : S.CanonicalBaseMapCommutes TA g Jm := by
  exact S.canonicalBaseMap_algebraMap TA g Jm

abbrev canonicalFrameMatrix : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (S.FrameChartField TA g Jm) :=
  Matrix.of fun a b => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inl (a, b)))

abbrev canonicalScalar : S.FrameChartField TA g Jm := algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inl ())))
abbrev canonicalParameter : S.FrameChartField TA g Jm := algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm)
abbrev canonicalOffset (l : Fin S.L) : S.FrameChartField TA g Jm := algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))
abbrev canonicalCoordinate (l : Fin S.jetData.rank) : S.FrameChartField TA g Jm := algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeCoordinate TA g Jm l)

private theorem frameChartPolyEval_C_eq_canonical (c : powerSubalgebra k Q.baseIdeal q) : S.frameChartPolyEval TA g Jm (MvPolynomial.C c) = S.canonicalBaseMap TA g Jm c := by
  exact MvPolynomial.eval₂Hom_C _ _ _

def FrameEvalConstants : Prop := ∀ (c : powerSubalgebra k Q.baseIdeal q), S.frameChartPolyEval TA g Jm (MvPolynomial.C c) = S.canonicalBaseMap TA g Jm c
theorem frame_eval_constants : S.FrameEvalConstants TA g Jm := by
  exact S.frameChartPolyEval_C_eq_canonical TA g Jm

private theorem frameChartPolyEval_X_none_eq_canonical : S.frameChartPolyEval TA g Jm (MvPolynomial.X none) = S.canonicalScalar TA g Jm := by
  rw [frameChartPolyEval.eq_def, MvPolynomial.eval₂Hom_X']

def FrameEvalScalar : Prop := S.frameChartPolyEval TA g Jm (MvPolynomial.X none) = S.canonicalScalar TA g Jm
theorem frame_eval_scalar : S.FrameEvalScalar TA g Jm := by
  exact S.frameChartPolyEval_X_none_eq_canonical TA g Jm

private theorem frameChartPolyEval_X_some_eq_canonical (a b : Fin S.jetData.rank) : S.frameChartPolyEval TA g Jm (MvPolynomial.X (some (a, b))) = S.canonicalFrameMatrix TA g Jm a b := by
  exact MvPolynomial.eval₂Hom_X' _ _ _

def FrameEvalMatrixEntries : Prop := ∀ (a b : Fin S.jetData.rank), S.frameChartPolyEval TA g Jm (MvPolynomial.X (some (a, b))) = S.canonicalFrameMatrix TA g Jm a b
theorem frame_eval_matrix_entries : S.FrameEvalMatrixEntries TA g Jm := by
  exact S.frameChartPolyEval_X_some_eq_canonical TA g Jm

private theorem framePolyEval_canonical_eq_frameChartPolyEval : S.framePolyEval (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) = S.frameChartPolyEval TA g Jm := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · exact (MvPolynomial.eval₂Hom_C _ _ c).trans (S.frameChartPolyEval_C_eq_canonical TA g Jm c).symm
  · rcases o with _ | ⟨a, b⟩
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (S.frameChartPolyEval_X_none_eq_canonical TA g Jm).symm
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (S.frameChartPolyEval_X_some_eq_canonical TA g Jm a b).symm

def FramePolyEvalCanonical : Prop := S.framePolyEval (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) = S.frameChartPolyEval TA g Jm
theorem framePolyEval_canonical_eq : S.FramePolyEvalCanonical TA g Jm := by
  exact S.framePolyEval_canonical_eq_frameChartPolyEval TA g Jm

private theorem frameChartPolyEval_mapMatrix_variables : (S.frameChartPolyEval TA g Jm).mapMatrix (Matrix.of fun a b : Fin S.jetData.rank =>
      (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))) =
      S.canonicalFrameMatrix TA g Jm := by
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, S.frameChartPolyEval_X_some_eq_canonical]

private theorem frameChartPolyEval_frameDenominatorPoly : S.frameChartPolyEval TA g Jm S.frameDenominatorPoly = S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f := by
  refine (map_mul _ _ _).trans ?_
  refine congr_arg₂ (· * ·) ((map_mul _ _ _).trans (congr_arg₂ (· * ·) (S.frameChartPolyEval_X_none_eq_canonical TA g Jm)
    ((RingHom.map_det _ _).trans (congrArg Matrix.det (S.frameChartPolyEval_mapMatrix_variables TA g Jm)))))
    (S.frameChartPolyEval_C_eq_canonical TA g Jm S.f)

def FrameDenominatorEvaluates : Prop := S.frameChartPolyEval TA g Jm S.frameDenominatorPoly = S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f
theorem frame_denominator_evaluates : S.FrameDenominatorEvaluates TA g Jm := by
  exact S.frameChartPolyEval_frameDenominatorPoly TA g Jm

private theorem isUnit_canonicalScalar_mul_det_mul_f (hu : S.FrameDenominatorIsUnit TA g Jm) :
    IsUnit (S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f) := by
  rw [← S.frameChartPolyEval_frameDenominatorPoly TA g Jm]
  exact hu

def CanonicalDenominatorIsUnit : Prop := ∀ (_hu : S.FrameDenominatorIsUnit TA g Jm),
    IsUnit (S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f)
theorem canonical_denominator_isUnit : S.CanonicalDenominatorIsUnit TA g Jm := by
  exact S.isUnit_canonicalScalar_mul_det_mul_f TA g Jm

abbrev canonicalPoint (hu : S.FrameDenominatorIsUnit TA g Jm) : S.ParameterRing →ₐ[k] S.FrameChartField TA g Jm :=
  S.pointOfCoordinates (S.canonicalBaseMap TA g Jm) (S.canonical_base_map_commutes TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) (S.canonicalParameter TA g Jm)
    (S.canonicalOffset TA g Jm) (Matrix.vecMul (S.canonicalCoordinate TA g Jm) (S.canonicalFrameMatrix TA g Jm))

private theorem canonicalPoint_C (hu : S.FrameDenominatorIsUnit TA g Jm) (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    S.canonicalPoint TA g Jm hu (MvPolynomial.C z) = S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) z := by
  exact S.pointOfCoordinates_C _ _ _ _ _ _ _ _ z

def CanonicalPointOnFrameRing : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f),
    S.canonicalPoint TA g Jm hu (MvPolynomial.C z) = S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) z
theorem canonical_point_on_frame_ring : S.CanonicalPointOnFrameRing TA g Jm := by
  exact S.canonicalPoint_C TA g Jm

private theorem canonicalPoint_parameter (hu : S.FrameDenominatorIsUnit TA g Jm) : S.canonicalPoint TA g Jm hu (MvPolynomial.X none) = S.canonicalParameter TA g Jm := by
  exact S.pointOfCoordinates_parameter _ _ _ _ _ _ _ _

def CanonicalPointOnParameter : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm), S.canonicalPoint TA g Jm hu (MvPolynomial.X none) = S.canonicalParameter TA g Jm
theorem canonical_point_on_parameter : S.CanonicalPointOnParameter TA g Jm := by
  exact S.canonicalPoint_parameter TA g Jm

private theorem canonicalPoint_offset (hu : S.FrameDenominatorIsUnit TA g Jm) (l : Fin S.L) :
    S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inl l))) = S.canonicalOffset TA g Jm l := by
  exact S.pointOfCoordinates_offset _ _ _ _ _ _ _ _ l

def CanonicalPointOnOffsets : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (l : Fin S.L),
    S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inl l))) = S.canonicalOffset TA g Jm l
theorem canonical_point_on_offsets : S.CanonicalPointOnOffsets TA g Jm := by
  exact S.canonicalPoint_offset TA g Jm

private theorem canonicalPoint_coordinate (hu : S.FrameDenominatorIsUnit TA g Jm) (b : Fin S.jetData.rank) :
    S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inr b))) = Matrix.vecMul (S.canonicalCoordinate TA g Jm) (S.canonicalFrameMatrix TA g Jm) b := by
  exact S.pointOfCoordinates_coordinate _ _ _ _ _ _ _ _ b

def CanonicalPointOnCoordinates : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (b : Fin S.jetData.rank),
    S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inr b))) = Matrix.vecMul (S.canonicalCoordinate TA g Jm) (S.canonicalFrameMatrix TA g Jm) b
theorem canonical_point_on_coordinates : S.CanonicalPointOnCoordinates TA g Jm := by
  exact S.canonicalPoint_coordinate TA g Jm

private theorem canonicalPoint_base (hu : S.FrameDenominatorIsUnit TA g Jm) (c : powerSubalgebra k Q.baseIdeal q) : S.canonicalPoint TA g Jm hu (S.universalScalar c) = S.canonicalBaseMap TA g Jm c := by
  exact S.pointOfCoordinates_base _ _ _ _ _ _ _ _ c

def CanonicalPointOnBase : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (c : powerSubalgebra k Q.baseIdeal q), S.canonicalPoint TA g Jm hu (S.universalScalar c) = S.canonicalBaseMap TA g Jm c
theorem canonical_point_on_base : S.CanonicalPointOnBase TA g Jm := by
  exact S.canonicalPoint_base TA g Jm

private theorem canonicalPoint_frameMatrix (hu : S.FrameDenominatorIsUnit TA g Jm) : S.universalFrameMatrix.map (S.canonicalPoint TA g Jm hu) = S.canonicalFrameMatrix TA g Jm := by
  exact S.pointOfCoordinates_frameMatrix _ _ _ _ _ _ _ _

def CanonicalPointOnFrameMatrix : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm), S.universalFrameMatrix.map (S.canonicalPoint TA g Jm hu) = S.canonicalFrameMatrix TA g Jm
theorem canonical_point_on_frame_matrix : S.CanonicalPointOnFrameMatrix TA g Jm := by
  exact S.canonicalPoint_frameMatrix TA g Jm

private theorem canonicalPoint_frameCoordinate (hu : S.FrameDenominatorIsUnit TA g Jm) (l : Fin S.jetData.rank) : S.canonicalPoint TA g Jm hu (S.universalFrameCoordinate l) = S.canonicalCoordinate TA g Jm l := by
  exact S.pointOfCoordinates_frameCoordinate _ _ _ _ _ _ _ _ (S.canonicalCoordinate TA g Jm) rfl l

def CanonicalPointOnFrameCoordinates : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (l : Fin S.jetData.rank), S.canonicalPoint TA g Jm hu (S.universalFrameCoordinate l) = S.canonicalCoordinate TA g Jm l
theorem canonical_point_on_frame_coordinates : S.CanonicalPointOnFrameCoordinates TA g Jm := by
  exact S.canonicalPoint_frameCoordinate TA g Jm

private theorem canonicalPoint_scalar (hu : S.FrameDenominatorIsUnit TA g Jm) :
    S.canonicalPoint TA g Jm hu (S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
      (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none))) = S.canonicalScalar TA g Jm := by
  refine (S.canonicalPoint_C TA g Jm hu (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none))).trans ?_
  exact (IsLocalization.Away.lift_eq _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

def CanonicalPointOnScalar : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm),
    S.canonicalPoint TA g Jm hu (S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
      (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none))) = S.canonicalScalar TA g Jm
theorem canonical_point_on_scalar : S.CanonicalPointOnScalar TA g Jm := by
  exact S.canonicalPoint_scalar TA g Jm

private theorem canonicalPoint_C_frameDenominatorPoly (hu : S.FrameDenominatorIsUnit TA g Jm) :
    S.canonicalPoint TA g Jm hu (MvPolynomial.C (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) =
      S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f := by
  refine (S.canonicalPoint_C TA g Jm hu _).trans ((IsLocalization.Away.lift_eq _ _ _).trans ?_)
  exact (RingHom.congr_fun (S.framePolyEval_canonical_eq_frameChartPolyEval TA g Jm) _).trans
    (S.frameChartPolyEval_frameDenominatorPoly TA g Jm)

def CanonicalPointOnDenominator : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm),
    S.canonicalPoint TA g Jm hu (MvPolynomial.C (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.frameDenominatorPoly)) =
      S.canonicalScalar TA g Jm * (S.canonicalFrameMatrix TA g Jm).det * S.canonicalBaseMap TA g Jm S.f
theorem canonical_point_on_denominator : S.CanonicalPointOnDenominator TA g Jm := by
  exact S.canonicalPoint_C_frameDenominatorPoly TA g Jm

private theorem ringHom_map_sum_mul {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T) {n : ℕ} (x y : Fin n → R) :
    φ (∑ l, x l * y l) = ∑ l, φ (x l) * φ (y l) := by
  simp only [map_sum, map_mul]

private theorem coordinateImage_coordinate (hu : S.FrameDenominatorIsUnit TA g Jm) (b : Fin S.jetData.rank) :
    S.coordinateImage TA g Jm hu (Sum.inr (Sum.inr b)) = Matrix.vecMul (S.canonicalCoordinate TA g Jm) (S.canonicalFrameMatrix TA g Jm) b := by
  exact ringHom_map_sum_mul (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (fun l => S.tubeCoordinate TA g Jm l)
    (fun l => S.frameVariable TA g Jm (Sum.inl (l, b)))

def CoordinateImageOnCoordinates : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (b : Fin S.jetData.rank),
    S.coordinateImage TA g Jm hu (Sum.inr (Sum.inr b)) = Matrix.vecMul (S.canonicalCoordinate TA g Jm) (S.canonicalFrameMatrix TA g Jm) b
theorem coordinate_image_on_coordinates : S.CoordinateImageOnCoordinates TA g Jm := by
  exact S.coordinateImage_coordinate TA g Jm

private theorem algebraMap_parameter_pow_mul_offset (l' : Fin S.L) :
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l'))) =
      S.canonicalParameter TA g Jm ^ S.M * S.canonicalOffset TA g Jm l' := by
  simp only [map_mul, map_pow]

def ParameterPowerTimesOffset : Prop := ∀ (l' : Fin S.L),
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l'))) =
      S.canonicalParameter TA g Jm ^ S.M * S.canonicalOffset TA g Jm l'
theorem parameter_pow_mul_offset : S.ParameterPowerTimesOffset TA g Jm := by
  exact S.algebraMap_parameter_pow_mul_offset TA g Jm

def framePolyToField : S.FrameVariablePolyRing →+* S.FrameChartField TA g Jm :=
  MvPolynomial.eval₂Hom ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
      ((S.toFrameChartAlgebra TA g Jm).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))))
    (fun z => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z))

private theorem framePolyToField_comp : (S.framePolyToField TA g Jm).comp S.framePolyToVariables = S.frameChartPolyEval TA g Jm := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, framePolyToVariables.eq_def, framePolyToField.eq_def, frameChartPolyEval.eq_def, MvPolynomial.eval₂Hom_C]
  · rcases o with _ | ⟨a, b⟩ <;>
      simp only [RingHom.comp_apply, framePolyToVariables.eq_def, framePolyToField.eq_def, frameChartPolyEval.eq_def, MvPolynomial.eval₂Hom_X']

private theorem framePolyToField_isUnit (hu : S.FrameDenominatorIsUnit TA g Jm) : IsUnit (S.framePolyToField TA g Jm S.frameDenominatorInPoly) := by
  have h := RingHom.congr_fun (S.framePolyToField_comp TA g Jm) S.frameDenominatorPoly
  rw [RingHom.comp_apply] at h
  show IsUnit (S.framePolyToField TA g Jm (S.framePolyToVariables S.frameDenominatorPoly))
  rw [h]
  exact hu

def frameLocalizationToField (hu : S.FrameDenominatorIsUnit TA g Jm) : S.FrameVariableLocalization →+* S.FrameChartField TA g Jm :=
  IsLocalization.Away.lift S.frameDenominatorInPoly (S.framePolyToField_isUnit TA g Jm hu)

private theorem frameLocalizationToField_algebraMap (hu : S.FrameDenominatorIsUnit TA g Jm) (p : S.FrameVariablePolyRing) :
    S.frameLocalizationToField TA g Jm hu (algebraMap S.FrameVariablePolyRing S.FrameVariableLocalization p) = S.framePolyToField TA g Jm p := by
  exact IsLocalization.Away.lift_eq _ _ p

private theorem framePolyToField_C (c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) :
    S.framePolyToField TA g Jm (MvPolynomial.C c) =
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) c)) :=
  MvPolynomial.eval₂Hom_C _ _ c

private theorem framePolyToField_X (z : S.FrameVariables) :
    S.framePolyToField TA g Jm (MvPolynomial.X z) = algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) :=
  MvPolynomial.eval₂Hom_X' _ _ z

private theorem frameRingLift_canonical_eq (hu : S.FrameDenominatorIsUnit TA g Jm) :
    S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm)
      (S.canonical_denominator_isUnit TA g Jm hu) =
      (S.frameLocalizationToField TA g Jm hu).comp S.frameRingToFrameLocalization :=
  IsLocalization.lift_unique _ fun p =>
    (congrArg (S.frameLocalizationToField TA g Jm hu) (IsLocalization.Away.lift_eq _ _ p)).trans
      ((S.frameLocalizationToField_algebraMap TA g Jm hu _).trans
        ((RingHom.congr_fun (S.framePolyToField_comp TA g Jm) p).trans
          (RingHom.congr_fun (S.framePolyEval_canonical_eq_frameChartPolyEval TA g Jm) p).symm))

private theorem canonicalPoint_toRingHom_eq (hu : S.FrameDenominatorIsUnit TA g Jm) :
    (S.canonicalPoint TA g Jm hu : S.ParameterRing →+* S.FrameChartField TA g Jm) =
      (S.frameLocalizationToField TA g Jm hu).comp S.coordinateRingToFrameLocalization := by
  refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
  · exact (S.canonicalPoint_C TA g Jm hu z).trans ((RingHom.congr_fun (S.frameRingLift_canonical_eq TA g Jm hu) z).trans
      (congrArg (S.frameLocalizationToField TA g Jm hu) (MvPolynomial.eval₂Hom_C _ _ z).symm))
  · refine Eq.trans ?_ (congrArg (S.frameLocalizationToField TA g Jm hu) (MvPolynomial.eval₂Hom_X' _ _ o).symm)
    rcases o with _ | (l | b)
    · refine (S.canonicalPoint_parameter TA g Jm hu).trans ?_
      refine Eq.trans ?_ (S.frameLocalizationToField_algebraMap TA g Jm hu _).symm
      refine Eq.trans ?_ (S.framePolyToField_C TA g Jm _).symm
      exact congrArg (fun y => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.toFrameChartAlgebra TA g Jm y)) TA.embeddingData_parameter
    · exact (S.canonicalPoint_offset TA g Jm hu l).trans ((S.framePolyToField_X TA g Jm (Sum.inr (Sum.inr l))).symm.trans
        (S.frameLocalizationToField_algebraMap TA g Jm hu _).symm)
    · refine (S.canonicalPoint_coordinate TA g Jm hu b).trans ?_
      refine Eq.trans ?_ (S.frameLocalizationToField_algebraMap TA g Jm hu _).symm
      refine Eq.trans ?_ (ringHom_map_sum_mul (S.framePolyToField TA g Jm) (fun l => MvPolynomial.C (MvPolynomial.X (some l)))
        (fun l => MvPolynomial.X (Sum.inl (l, b)))).symm
      show (∑ l, S.canonicalCoordinate TA g Jm l * S.canonicalFrameMatrix TA g Jm l b) = _
      exact Finset.sum_congr rfl fun l _ =>
        congr_arg₂ (· * ·) (S.framePolyToField_C TA g Jm _).symm (S.framePolyToField_X TA g Jm _).symm

private theorem canonicalPoint_eq_comp (hu : S.FrameDenominatorIsUnit TA g Jm) (x : S.ParameterRing) :
    S.canonicalPoint TA g Jm hu x = (S.frameLocalizationToField TA g Jm hu) (S.coordinateRingToFrameLocalization x) := by
  exact RingHom.congr_fun (S.canonicalPoint_toRingHom_eq TA g Jm hu) x

def CanonicalPointFactors : Prop := ∀ (hu : S.FrameDenominatorIsUnit TA g Jm) (x : S.ParameterRing),
    S.canonicalPoint TA g Jm hu x = (S.frameLocalizationToField TA g Jm hu) (S.coordinateRingToFrameLocalization x)
theorem canonical_point_factors : S.CanonicalPointFactors TA g Jm := by
  exact S.canonicalPoint_eq_comp TA g Jm

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
