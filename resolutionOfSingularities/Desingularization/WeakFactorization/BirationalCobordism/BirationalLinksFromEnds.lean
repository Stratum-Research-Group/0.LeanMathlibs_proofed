import Desingularization.WeakFactorization.BirationalCobordism.BlowupAssembly
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.ExceptionalIdealPrincipal
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.DegreeLocusCharts
import Desingularization.WeakFactorization.InvariantCharts.QuotientCharts
import Desingularization.WeakFactorization.InvariantCharts.SlicesCoveredByCharts
import Desingularization.WeakFactorization.InvariantCharts.QuotientIndependentOfDegree
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.CoherenceOfWeightedPowers
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.DegreesOfChartAlgebra
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.QuotientSaturated
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.HomogeneousSpansAgree
import Desingularization.WeakFactorization.BirationalCobordism.ChartsHaveHomogeneousUnit
import Desingularization.WeakFactorization.BirationalCobordism.SideSliceCriterion
import Desingularization.WeakFactorization.BirationalCobordism.UnitOffBoundary
import Desingularization.WeakFactorization.BirationalCobordism.SlicesNonempty
import Desingularization.WeakFactorization.BirationalCobordism.FreeWhereBoundaryTrivial
import Desingularization.WeakFactorization.Cobordism.OffUnitIdeals.OffUnitCondition
import Desingularization.WeakFactorization.BirationalCobordism.SideBlowups
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations

universe u
variable (k : Type u) [Field k]

theorem exists_birationalLinks_of_ends
    (hEn : ∀ [Desingularization.PerfectBaseField k] {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K)
      (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D) :
    LinksBetweenChambers k := by
  intro hperf K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D
  haveI : Desingularization.PerfectBaseField k := ⟨hperf⟩
  
  have hBW : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D := exceptional_principal k F Y I a₀ b₀ J0 Jinf D
  have hBO : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D := degree_locus_charts k F Y I a₀ b₀ J0 Jinf D
  have hAO : DegreeIdealsTrivialOffBoundary k F Y I a₀ b₀ J0 Jinf D :=
    Cobordism.OffUnitIdeals.off_unit_condition k F Y I a₀ b₀ J0 Jinf D
  
  have hEnd : EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D := hEn F Y I a₀ b₀ J0 Jinf D
  
  have hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.slicesCoveredByCharts_of_basicOpenChart <;> assumption
  have hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.quotient_charts <;> assumption
  have hI : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.quotientIndependentOfDegree_of_basicOpenChart <;> assumption
  have hS : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D := by
    apply Saturation.homogeneousSpansAgree <;> assumption
  have hSQ : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D := by
    apply Saturation.quotientSaturated <;> assumption
  have hM : WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D :=
    Saturation.weightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D
  have hA : DegreeIdealsNonzero k F Y I a₀ b₀ J0 Jinf D :=
    Saturation.degreeIdealsNonzero k F Y I a₀ b₀ J0 Jinf D
  have hU : ChartsHaveHomogeneousUnit k F Y I a₀ b₀ J0 Jinf D := by
    apply chartsHaveHomogeneousUnit
  have hSide : SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D := by
    apply sideSliceCriterion_of_basicOpenChart <;> assumption
  have hO : UnitOffBoundary k F Y I a₀ b₀ J0 Jinf D := by
    apply unitOffBoundary
  have hN : SlicesNonempty k F Y I a₀ b₀ J0 Jinf D := by
    apply slicesNonempty
  have hF : FreeWhereBoundaryTrivial k F Y I a₀ b₀ J0 Jinf D := by
    apply freeWhereBoundaryTrivial
  have hSB : SideQuotientsAreBlowups k F Y I a₀ b₀ J0 Jinf D := by
    apply side_blowup <;> assumption
  exact ⟨chamber_of_charts k F Y I a₀ b₀ J0 Jinf D hBO hC hQ hS hSQ hU hEnd hM hF hI hN,
    wall_of_charts k F Y I a₀ b₀ J0 Jinf D hBO hC hQ hS hSQ hSide hM hO hF hSB hA hN hAO⟩

end Desingularization.WeakFactorization.BirationalCobordism
