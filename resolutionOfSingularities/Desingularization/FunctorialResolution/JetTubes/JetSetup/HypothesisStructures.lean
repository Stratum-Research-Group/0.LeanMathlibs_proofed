import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchesInvertingParameter
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SncPowers
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def ExistsStableData (hρ : IsRepresentation S.ρ) : Prop :=
  ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ)

def ChartMapsForAllData (T6 : S.TubeCover) : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering → S.TubeChartsMapSmoothly T6 D.affineChart D.coordinate_mem_affineChart

def CoherentOnFrames : Prop :=
  ∀ (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i),
    (∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) →
    (∀ R ∈ F.X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B) →
    ∀ J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField, Desingularization.LogRegularModels.IsCoherentIdeal F.X J → S.SupNormsCoherent Ach hco J

def ChartIdealComparison (T6 : S.TubeCover) : Prop :=
  ∀ {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)),
    (∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) →
    ∀ (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ), (∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R) →
    S.TubeChartsMapSmoothly T6 Ach hco → S.PowersRegularOver Ach hco J d → S.SupNormsCoherent Ach hco J → S.TubeChartCondition T6 Ach J k₀ d

structure FullHypotheses (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) : Prop where
  exists_stable_data : S.ExistsStableData hρ
  chart_maps : S.ChartMapsForAllData T6
  chart_ideal_comparison : S.ChartIdealComparison T6

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
