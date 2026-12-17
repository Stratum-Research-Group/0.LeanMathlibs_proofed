import Desingularization.FunctorialResolution.JetTubes.JetSetup.GroupStablePatchData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.HypothesisStructures
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothChartAtParameter
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameInvariance
import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentOfInvariants
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartGluing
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
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

def JetCompatibilityForAllSetups : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.TubeCover →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → S.NormalizedIdealsExist

def JetGluingForAllSetups : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.TubeCover →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → S.FactorSpansAgree

def JetStabilityForAllSetups : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.TubeCover →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → ∀ hρ : IsRepresentation S.ρ, S.FittingIdealCoactionStable hρ

def NormalizationStabilityForAllSetups : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.TubeCover →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → ∀ hρ : IsRepresentation S.ρ, S.WeightedFittingIdealCoactionStable hρ

theorem groupAction_output_of_ingredients (hJJ : JetCompatibilityForAllSetups.{u}) (hGJ : JetGluingForAllSetups.{u}) (hSJ : JetStabilityForAllSetups.{u}) (hSN : NormalizationStabilityForAllSetups.{u}) :
    ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
      (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (_T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
      (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → S.ExistsStableData hρ := by
  intro k _ A K _ _ _ _ Q q m _ S T6 hρ hChart
  have : Desingularization.PerfectBaseField k := ⟨S.perfectField⟩
  have h62 : S.SmoothChartsExist := S.smoothChartsExist_of_parameter S.exists_smooth_chart_at_parameter
  have h63a : S.FormalFiberInvariance := S.fiberCondition_frame_invariant
  exact S.exists_groupStable_patchData_of_tube hρ T6 h62 h63a (S.descent_of_invariance h62 h63a)
    (hJJ k A K Q q m S T6 hChart) S.charts_glue (hGJ k A K Q q m S T6 hChart)
    (hSJ k A K Q q m S T6 hChart hρ) (hSN k A K Q q m S T6 hChart hρ)

end

end Desingularization.FunctorialResolution.JetTubes
