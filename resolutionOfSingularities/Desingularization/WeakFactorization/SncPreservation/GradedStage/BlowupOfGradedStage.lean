import Desingularization.WeakFactorization.SncPreservation.GradedStages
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
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SncPreservation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials

universe u

variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

def GradedStage.frame {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j :=
  _root_.Desingularization.LogRegularModels.TorusInvariantPair.mk X G π h.stage.isNormalVariety h.invariant_space h.stage.isCoherentIdeal h.invariant_ideal h.stage.good_of_one_mem

theorem GradedStage.pullback_principal {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) :
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer h.frame := by
  intro R hR
  exact h.stage.isPrincipalAt R hR

theorem GradedStage.isAdmissibleIdeal {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) (hJi : G.IsInvariantIdeal X J) (hOff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J) : h.frame.IsAdmissibleIdeal X J := by
  show _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ G.IsInvariantIdeal X J ∧
    _root_.Desingularization.LogRegularModels.IsCosupportedIn X J (_root_.Desingularization.LogRegularModels.pullback X π)
  refine ⟨hJ, hJi, ?_⟩
  have hcos : _root_.Desingularization.LogRegularModels.IsCosupportedIn X J π :=
    Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem
      (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
      h.stage.isNormalVariety hJ h.stage.isCoherentIdeal hOff
  intro R hR
  rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem
    h.stage.isNormalVariety h.stage.isCoherentIdeal hR]
  exact hcos R hR

theorem GradedStage.unitOffBoundary_of_isAdmissibleIdeal {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : h.frame.IsAdmissibleIdeal X J) : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J := by
  obtain ⟨hJc, -, hcos⟩ := hJ
  intro R hR h1
  have hrad : _root_.Desingularization.LogRegularModels.pullback X π R ⊆
      _root_.Desingularization.LogRegularModels.radical R (J R) := hcos R hR
  rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem
    h.stage.isNormalVariety h.stage.isCoherentIdeal hR] at hrad
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R (J R) = J R := by
    obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := h.stage.isNormalVariety
    have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hX ▸ hR
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
      rw [hX]
      exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
    obtain ⟨S, -, -, -, hS⟩ := hJc A (hs A hA) hAX
    rw [hS R hRA]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  exact NormalizedBlowupModelProperties.one_mem_of_one_mem_rad hspan (hrad h1)

theorem GradedStage.exists_chain {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) :
    ∃ c : Desingularization.SemistableReduction.BallPresentations.PresentationChain h.frame h.frame.X, c.M = [] ∧ ∀ J, c.IsStable X J ↔ (_root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ G.IsInvariantIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J) := by
  obtain ⟨c, hc, hst⟩ := Desingularization.WeakFactorization.CobordismExistence.exists_torus_stable_chain k h.frame h.frame.X
  refine ⟨c, hc, fun J => (hst X J).trans ⟨fun hJ => ?_, fun hJ => ?_⟩⟩
  · have hoff := h.unitOffBoundary_of_isAdmissibleIdeal hJ
    obtain ⟨hJc, hJi, -⟩ := hJ
    exact ⟨hJc, hJi, hoff⟩
  · obtain ⟨hJc, hJi, hoff⟩ := hJ
    exact h.isAdmissibleIdeal hJc hJi hoff

theorem GradedStage.blowup {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : GradedStage G X π) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) (hJi : G.IsInvariantIdeal X J) (hOff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J) : GradedStage G (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) (_root_.Desingularization.LogRegularModels.pullback X π) := by
  have hmod : h.frame.IsNormalizedBlowupModel (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) := by
    unfold _root_.Desingularization.LogRegularModels.TorusInvariantPair.IsNormalizedBlowupModel
    exact ⟨J, h.isAdmissibleIdeal hJ hJi hOff, rfl⟩
  obtain ⟨-, hcov, -, hadm, -⟩ := (ChartProperties.normalizedBlowupModelProperties k).var hmod
  obtain ⟨-, hinv, -⟩ := hadm
  have hst := stageNormalizedBlowup k K X π J h.stage.isNormalVariety h.stage.isCoherentIdeal
    h.stage.good_of_one_mem hJ hOff
  exact ⟨hst.1 (hst.2.1 h.stage.isPrincipalAt), hcov, hinv⟩

end Desingularization.WeakFactorization.SncPreservation
