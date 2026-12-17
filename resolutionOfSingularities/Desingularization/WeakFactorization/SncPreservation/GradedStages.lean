import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControlProperties
import Desingularization.WeakFactorization.CobordismExistence.TorusStableChainsAndFrames
import Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.StageNormalizedBlowup
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealOfCutOutByBoundary
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure GradedStage {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  stage : Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage X π
  invariant_space : G.IsCoveredByInvariantCharts X
  invariant_ideal : G.IsInvariantIdeal X π
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def PrincipalizationStep : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K), GradedStage G X π →
  ∃ (I₁ σ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (N : ℕ), _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I₁ ∧ G.IsInvariantIdeal X I₁ ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π I₁ ∧ GradedStage G (_root_.Desingularization.LogRegularModels.normalizedBlowup X I₁) (_root_.Desingularization.LogRegularModels.pullback X π) ∧
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X I₁) σ ∧ G.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X I₁) σ ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt σ R) ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup X I₁) (_root_.Desingularization.LogRegularModels.pullback X π) σ ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁, (1 : K) ∉ σ R → _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R) ∧ 0 < N ∧
    ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁ ∧ Desingularization.SemistableReduction.BallPresentations.powIdeal σ N R ⊆ _root_.Desingularization.LogRegularModels.pullback X π R

def GoodnessStep : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π σ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Gs : Set (Subalgebra k K)) (N : ℕ), GradedStage G X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X σ → G.IsInvariantIdeal X σ →
  (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt σ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π σ → (∀ R ∈ X, (1 : K) ∉ σ R → _root_.Desingularization.LogRegularModels.IsLogRegular π R) → 0 < N → Gs ⊆ X →
  (∀ R ∈ Gs, Desingularization.SemistableReduction.BallPresentations.powIdeal σ N R ⊆ π R) →
  ∃ I, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I ∧ G.IsInvariantIdeal X I ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π I ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R) ∧ Gs ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup X I

def GoodnessStepOfPrincipalSum : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π σ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Gs : Set (Subalgebra k K)) (N : ℕ), GradedStage G X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X σ → G.IsInvariantIdeal X σ →
  (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt σ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π σ → (∀ R ∈ X, (1 : K) ∉ σ R → _root_.Desingularization.LogRegularModels.IsLogRegular π R) → 0 < N → Gs ⊆ X →
  (∀ R ∈ Gs, Desingularization.SemistableReduction.BallPresentations.powIdeal σ N R ⊆ π R) → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal σ (2 * N)) π) R) →
  ∃ I, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I ∧ G.IsInvariantIdeal X I ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π I ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R) ∧ Gs ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup X I

def GoodAfterBlowupKeepingSnc : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K), GradedStage G X π →
  ∃ I, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I ∧ G.IsInvariantIdeal X I ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π I ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R) ∧ ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I

end Desingularization.WeakFactorization.SncPreservation
