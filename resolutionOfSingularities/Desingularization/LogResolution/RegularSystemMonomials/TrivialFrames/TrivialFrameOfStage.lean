import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SchemeModels.GradedFrames.InitialFrameOfModel
import Desingularization.SemistableReduction.SchemeModels.TrivialChainsFromLocalRefinement
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealOfCutOutByBoundary
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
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
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace TrivialFrames
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem trivialGrading_isInvariantIdeal {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) : (_root_.Desingularization.SemistableReduction.SchemeModels.trivialGrading : _root_.Desingularization.LogRegularModels.TorusGrading k K 0).IsInvariantIdeal X J := by
  intro A hA _ hsub
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hsub
  exact ⟨S, hSA, fun f _ => ⟨0, Submodule.mem_top⟩, hS⟩

theorem trivialGrading_isCoveredByInvariantCharts {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) : (_root_.Desingularization.SemistableReduction.SchemeModels.trivialGrading : _root_.Desingularization.LogRegularModels.TorusGrading k K 0).IsCoveredByInvariantCharts X := by
  intro R hR
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  rw [hXs] at hR
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR
  refine ⟨A, hs A hAs, SemistableReduction.SchemeModels.GradedFrames.trivialGrading_isInvariant A, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem hAs
end TrivialFrames

theorem trivialFrameOfStage (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.TrivialFrameOfStage k := by
  intro K _ _ X π n h htr
  have hSS := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hNV := SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hCI := SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hSS
    (SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) hNV
  have hpull : ∀ R ∈ X, LogRegularModels.pullback X π R = π R := fun R hR =>
    SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_self hCI h.isNormalVariety h.isCoherentIdeal hR
  refine ⟨⟨X, SemistableReduction.SchemeModels.trivialGrading, π, h.isNormalVariety,
    TrivialFrames.trivialGrading_isCoveredByInvariantCharts h.isNormalVariety, h.isCoherentIdeal,
    TrivialFrames.trivialGrading_isInvariantIdeal h.isCoherentIdeal, h.good_of_one_mem⟩,
    h.isPrincipalAt, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have h1 : Algebra.trdeg k ↥(IntermediateField.adjoin k ((SemistableReduction.SchemeModels.trivialGrading : LogRegularModels.TorusGrading k K 0).pc 0 : Set K)) ≤ n :=
      (trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective).trans htr
    have h2 := Cardinal.toNat_le_toNat h1 (Cardinal.natCast_lt_aleph0 (n := n))
    rw [Cardinal.toNat_natCast] at h2
    exact h2
  · intro J hJ hOne
    refine ⟨⟨hJ, TrivialFrames.trivialGrading_isInvariantIdeal hJ, ?_⟩, ?_⟩
    · intro R hR f hf
      have hf' : f ∈ π R := by
        rw [← hpull R hR]
        exact hf
      exact SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem
        hSS hNV h.isNormalVariety hJ h.isCoherentIdeal hOne R hR hf'
    · intro m hm
      simp [SemistableReduction.SchemeModels.trivialChain] at hm
  · rintro J ⟨⟨hJ, -, hcos⟩, -⟩
    refine ⟨hJ, fun R hR h1 => ?_⟩
    have hp : (1 : K) ∈ LogRegularModels.pullback X π R := by
      rw [hpull R hR]
      exact h1
    obtain ⟨-, m, hm⟩ := hcos R hR hp
    rw [one_pow] at hm
    rw [← SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_self hCI h.isNormalVariety hJ hR]
    have hsub : J R ⊆ {g | ∃ R0 ∈ X, LogRegularModels.Dominates R R0 ∧ g ∈ J R0} :=
      fun g hg => ⟨R, hR, ⟨le_rfl, fun _ hx => hx⟩, hg⟩
    exact Submodule.span_mono hsub hm
  · intro J R hR p hp f hf d
    rcases hp with hp | ⟨m, hm, -⟩
    · have hN : p.N = 0 := by
        rw [hp]
        rfl
      have hd : d = 0 := by
        ext i
        exact absurd i.isLt (by omega)
      subst hd
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, p.id0]
      exact hf
    · simp [SemistableReduction.SchemeModels.trivialChain] at hm

end Desingularization.LogResolution.RegularSystemMonomials
