import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericCoordinatesInSubalgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.ValuesOnDescentCharts
import Desingularization.FunctorialResolution.JetTubes.ChartComparisonAlgebra.ChartSubalgebraComparison
import Desingularization.FunctorialResolution.JetTubes.SubalgebraArcNorms.SubalgebraNorms
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace GeneratorUnits

def isUnit_scale_mul_det_of_coordinates {k F B1 : Type u} [Field k] [Field F] [Algebra k F] [CommRing B1] {n : ℕ} {W : Type}
    (R : Subalgebra k F) (ψ : MvPolynomial ((Fin n × Fin n) ⊕ Unit ⊕ W) B1 →+* F) (G : Matrix (Fin n) (Fin n) R) (l : R)
    (hG : ∀ a b, (G a b : F) = ψ (MvPolynomial.X (Sum.inl (a, b))))
    (hl : (l : F) = ψ (MvPolynomial.X (Sum.inr (Sum.inl ()))))
    (hu : IsUnit (ψ ((Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial ((Fin n × Fin n) ⊕ Unit ⊕ W) B1)).det *
        MvPolynomial.X (Sum.inr (Sum.inl ())))))
    (hinv : (ψ ((Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial ((Fin n × Fin n) ⊕ Unit ⊕ W) B1)).det *
        MvPolynomial.X (Sum.inr (Sum.inl ()))))⁻¹ ∈ R) :
    IsUnit (l * G.det) := by
  have hM : (R.val : R →+* F).mapMatrix G = ψ.mapMatrix (Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial ((Fin n × Fin n) ⊕ Unit ⊕ W) B1)) :=
    Matrix.ext fun a b => hG a b
  have e1 : ((G.det : R) : F) = ((R.val : R →+* F).mapMatrix G).det := RingHom.map_det (R.val : R →+* F) G
  have e : ((l * G.det : R) : F) = ψ ((Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial ((Fin n × Fin n) ⊕ Unit ⊕ W) B1)).det *
        MvPolynomial.X (Sum.inr (Sum.inl ()))) := by
    rw [Subalgebra.coe_mul, e1, hM, ← RingHom.map_det, hl, map_mul, mul_comm]
  exact JetTubes.SubalgebraArcNorms.isUnit_of_inv_mem _ (e ▸ hu.ne_zero) (e ▸ hinv)

end GeneratorUnits

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) [IsDomain (S.FrameChartAlgebra TA g Jm)]
  (R : Subalgebra k (S.FrameChartField TA g Jm))

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.tubeToFractionAlgHom_eq (e : S.TubeRing i j) : S.tubeToFractionAlgHom TA g Jm e = S.tubeToFraction TA g Jm e := rfl

variable (hE : ∀ e, S.tubeToFractionAlgHom TA g Jm e ∈ R) (hZ : ∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ R)

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.isUnit_scale_det_in_subalgebra
    (hdet : (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
      (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ R) :
    IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det) :=
  JetTubes.GeneratorUnits.isUnit_scale_mul_det_of_coordinates R
    ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)))
    (S.frameInSubalgebra TA g Jm R hZ) (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (fun _ _ => rfl) rfl
    ((IsLocalization.Away.algebraMap_isUnit (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))).map (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)))
    hdet

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.tubeToSubalgebra_parameter (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R) : S.tubeToSubalgebra TA g Jm R hE TA.embeddingData.parameter = ⟨_, hT⟩ :=
  Subtype.ext (((S.tubeToSubalgebra_val TA g Jm R hE TA.embeddingData.parameter).trans (JetSetup.GeneratorCharts.tubeToFractionAlgHom_eq S TA g Jm TA.embeddingData.parameter)).trans (ChartComparison.psi_parameter_property S TA g Jm hu hinj).symm)

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R) (y : HahnArc k κ R ⟨_, hT⟩) : HahnArc k κ (S.TubeRing i j) TA.embeddingData.parameter :=
  JetTubes.SubalgebraArcNorms.pullbackArc (S.tubeToSubalgebra TA g Jm R hE) (JetSetup.GeneratorCharts.tubeToSubalgebra_parameter S TA g Jm R hE hu hinj hT) y

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc_apply (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R) (y : HahnArc k κ R ⟨_, hT⟩) (e : S.TubeRing i j) :
    (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE hu hinj hT y).toAlgHom e = y.toAlgHom (S.tubeToSubalgebra TA g Jm R hE e) := rfl

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.norm_tubeToSubalgebra (hE' : ∀ e, S.tubeToFraction TA g Jm e ∈ R) {T' : R} (y : HahnArc k κ R T') (e : S.TubeRing i j) :
    hahnNorm (y.toAlgHom (S.tubeToSubalgebra TA g Jm R hE e)) = JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e) := by
  have h1 : S.tubeToSubalgebra TA g Jm R hE e = ⟨S.tubeToFraction TA g Jm e, hE' e⟩ :=
    Subtype.ext ((S.tubeToSubalgebra_val TA g Jm R hE e).trans (JetSetup.GeneratorCharts.tubeToFractionAlgHom_eq S TA g Jm e))
  exact (congrArg (fun x => hahnNorm (y.toAlgHom x)) h1).trans (JetTubes.SubalgebraArcNorms.subNorm_algHom_apply y.toAlgHom (hE' e)).symm

variable (hlg : IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det))
  (hf : (S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)))⁻¹ ∈ R)
  (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
  (hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R) (y : HahnArc k κ R ⟨_, hT⟩)

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc_frameCoord (l : Fin S.jetData.rank) :
    (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE hu hinj hT y).toAlgHom
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
      S.uValues (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu)) l := by
  rw [S.frameCoordinates_eq_eval]
  exact (congrArg y.toAlgHom (S.pointOfCoordinates_frameCoordinate (S.constantsToSubalgebra TA g Jm R hE) (S.constantsToSubalgebra_algebraMap TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
    (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
    (S.shiftInSubalgebra TA g Jm R hZ) _ (S.frameCoordInSubalgebra TA g Jm R hE) rfl l)).symm

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc_constant (c : powerSubalgebra k Q.baseIdeal q) :
    (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE hu hinj hT y).toAlgHom
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
      S.baseMap (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu)) c :=
  (congrArg y.toAlgHom (S.pointOfCoordinates_base (S.constantsToSubalgebra TA g Jm R hE) (S.constantsToSubalgebra_algebraMap TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
    (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
    (S.shiftInSubalgebra TA g Jm R hZ) (Matrix.vecMul (S.frameCoordInSubalgebra TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)) c)).symm

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc_parameter :
    (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE hu hinj hT y).toAlgHom
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) =
      S.tValue (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu)) :=
  (congrArg (fun e => y.toAlgHom (S.tubeToSubalgebra TA g Jm R hE e)) TA.embeddingData_parameter).symm.trans
    (congrArg y.toAlgHom (S.pointOfCoordinates_parameter (S.constantsToSubalgebra TA g Jm R hE) (S.constantsToSubalgebra_algebraMap TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
    (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
    (S.shiftInSubalgebra TA g Jm R hZ) (Matrix.vecMul (S.frameCoordInSubalgebra TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)))).symm

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.chartArc_isUnit_frame :
    IsUnit (S.uValues (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu)) i *
      S.uValues (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu)) j) :=
  (congrArg IsUnit (congrArg₂ (· * ·) (JetSetup.GeneratorCharts.chartArc_frameCoord S TA g Jm R hE hZ hlg hf hu hinj hT y i)
    (JetSetup.GeneratorCharts.chartArc_frameCoord S TA g Jm R hE hZ hlg hf hu hinj hT y j))).mp
    (JetTubes.SubalgebraArcNorms.isUnit_map_mul_pair (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE hu hinj hT y).toAlgHom.toRingHom _ _
      (IsLocalization.Away.algebraMap_isUnit _))

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.isUnit_shifted_coordinate {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    (hinv : (S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding h))⁻¹ ∈ R) :
    IsUnit (S.coordinateMapToSubalgebra TA g Jm R hE hZ hlg hf hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) :=
  genericPoint_isUnit (hσ := S.constantsToSubalgebra_algebraMap TA g Jm R hE) Subtype.val_injective (S.subalgebraGenericCoordinates TA g Jm R hE hZ hlg hf hu hinj) hh
    ⟨⟨_, hinv⟩, rfl⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
