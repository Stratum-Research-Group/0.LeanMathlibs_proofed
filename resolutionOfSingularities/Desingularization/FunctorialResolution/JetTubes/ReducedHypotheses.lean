import Desingularization.FunctorialResolution.JetTubes.JetSetup.ConclusionOfHypotheses
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChartConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem chartIdealComparison_of_tube (T6 : S.TubeCover) : S.ChartIdealComparison T6 := by
  intro ι Ach hco F hA J k₀ d hJ hsm hreg hsup
  exact S.tubeChartCondition_of_charts T6 Ach hco F hA J k₀ d hJ hsm hreg hsup

end JetSetup

def ReducedHypothesesForAll : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u) [CommRing A]
    [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) →
    S.ExistsStableData hρ ∧ S.ChartMapsForAllData T6

theorem fullHypothesesForAll_of_reduced (h : ReducedHypothesesForAll.{u}) : FullHypothesesForAll.{u} := by
  intro k _ _ p _ _ A K _ _ _ _ Q q m _ S T6 hρ hchart
  obtain ⟨hstable, hmaps⟩ := h k p A K Q q m S T6 hρ hchart
  exact ⟨hstable, hmaps, S.chartIdealComparison_of_tube T6⟩

end Desingularization.FunctorialResolution.JetTubes
