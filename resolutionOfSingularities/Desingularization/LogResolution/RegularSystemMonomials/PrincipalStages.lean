import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure PrincipalStage (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  isNormalVariety : _root_.Desingularization.LogRegularModels.IsNormalVariety X
  isCoherentIdeal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π
  isPrincipalAt : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π R
  good_of_one_mem : ∀ R ∈ X, (1 : K) ∈ π R → _root_.Desingularization.LogRegularModels.IsLogRegular π R

def OneMemOfOneMem (X : _root_.Desingularization.LogRegularModels.Model k K) (π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop := ∀ R ∈ X, (1 : K) ∈ π R → (1 : K) ∈ J R

def IsTransverseCutCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) (c : ℕ) : Prop :=
  ξ ∈ X ∧ (1 : K) ∈ π ξ ∧ ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ π R → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c

def CentersSeparated (X : _root_.Desingularization.LogRegularModels.Model k K) {h : ℕ} (ξ : Fin h → Subalgebra k K) : Prop := ∀ R ∈ X, ∀ i j, R ≤ ξ i → R ≤ ξ j → i = j
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def TrivialFrameOfStage : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ), Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage X π →
  Algebra.trdeg k K ≤ n → ∃ (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0) (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F), F.X = X ∧ F.π = π ∧
    (⟨K, 0, F, _root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F, pp⟩ : Desingularization.SemistableReduction.Cubes.LocalizedFrame k).effectiveDim ≤ n ∧
    (∀ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J → (_root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F).IsStable F.X J) ∧
    (∀ J, (_root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F).IsStable F.X J → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J) ∧ ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable (_root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F) J

def StageNormalizedBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π →
  (∀ R ∈ X, (1 : K) ∈ π R → _root_.Desingularization.LogRegularModels.IsLogRegular π R) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J →
  ((∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X π) R') → Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) (_root_.Desingularization.LogRegularModels.pullback X π)) ∧
  ((∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π R) → ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X π) R') ∧
  (∀ R ∈ X, (1 : K) ∈ J R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J ∧ _root_.Desingularization.LogRegularModels.pullback X π R = π R ∧ ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, _root_.Desingularization.LogRegularModels.Dominates R' R → R' = R) ∧
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X π R' → R' ∈ X ∧ (1 : K) ∈ π R') ∧
  (∀ ξ c, Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCutCenter X π ξ c → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCutCenter (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) (_root_.Desingularization.LogRegularModels.pullback X π) ξ c) ∧
  (∀ (h : ℕ) (ξ : Fin h → Subalgebra k K), Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated X ξ → Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) ξ) ∧
  ∀ T, _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T → (∃ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, _root_.Desingularization.LogRegularModels.Dominates T R') → _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) (_root_.Desingularization.LogRegularModels.pullback X π) T = _root_.Desingularization.LogRegularModels.pullback X π T

def NormalizedBlowupCompClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J → _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) J' → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) (_root_.Desingularization.LogRegularModels.pullback X π) J' →
  ∃ J'', _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J'' ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J'' ∧ _root_.Desingularization.LogRegularModels.normalizedBlowup X J'' = _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup X J) J'

def SeparateCenters : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (N : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (h : ℕ)
  (ξ : Fin h → Subalgebra k K), _root_.Desingularization.LogRegularModels.IsNormalVariety N → _root_.Desingularization.LogRegularModels.IsCoherentIdeal N π₀ → (∀ i, ξ i ∈ N) → (∀ i, ξ i ≠ ⊤) →
  (∀ i j, ξ i ≤ ξ j → i = j) → (∀ i, (1 : K) ∈ π₀ (ξ i)) →
  (∀ R ∈ N, ∀ i j, i ≠ j → R ≤ ξ i → R ≤ ξ j → (1 : K) ∉ π₀ R) →
  ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal N J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem N π₀ J ∧ (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup N J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback N π₀) R') ∧ Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated (_root_.Desingularization.LogRegularModels.normalizedBlowup N J) ξ

def TransverseCutOneCenter (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K)
  (c : ℕ), Algebra.trdeg k K ≤ n → Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage X π → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCutCenter X π ξ c → 0 < c →
  ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J ∧ (∀ R ∈ X, ¬ R ≤ ξ → (1 : K) ∈ J R) ∧
    ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, R' ≤ ξ → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback X π) ξ R' c

def TransverseCutAllCenters (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (h : ℕ)
  (ξ : Fin h → Subalgebra k K) (c : Fin h → ℕ), Algebra.trdeg k K ≤ n → Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage X π → (∀ i, Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCutCenter X π (ξ i) (c i)) →
  (∀ i, 0 < c i) → Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated X ξ →
  ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J ∧ ∀ i, ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, R' ≤ ξ i → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback X π) (ξ i) R' (c i)

def NormalCrossingsTransverseCut (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (h : ℕ)
  (ξ : Fin h → Subalgebra k K) (c : Fin h → ℕ), Algebra.trdeg k K ≤ n → Desingularization.LogResolution.RegularSystemMonomials.PrincipalStage X π → (∀ i, ξ i ∈ X) →
  (∀ i, ξ i ≠ ⊤) → (∀ i, (1 : K) ∈ π (ξ i)) → Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated X ξ → (∀ i, ∀ R ∈ X, R ≤ ξ i → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π (ξ i) R (c i)) →
  ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J ∧ (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π) R') ∧
    ∀ i, ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X J, R' ≤ ξ i → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback X π) (ξ i) R' (c i)

def EmbeddedResolutionOfSpace (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (N : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (h : ℕ)
  (ξ : Fin h → Subalgebra k K) (c : Fin h → ℕ), Algebra.trdeg k K ≤ n → _root_.Desingularization.LogRegularModels.IsNormalVariety N → _root_.Desingularization.LogRegularModels.IsCoherentIdeal N π₀ →
  (∀ R ∈ N, (1 : K) ∈ π₀ R → _root_.Desingularization.LogRegularModels.IsLogRegular π₀ R) → (∀ i, Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCutCenter N π₀ (ξ i) (c i)) → (∀ i, 0 < c i) →
  (∀ i j, ξ i ≤ ξ j → i = j) → (∀ R ∈ N, ∀ i j, i ≠ j → R ≤ ξ i → R ≤ ξ j → (1 : K) ∉ π₀ R) →
  ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal N J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem N π₀ J ∧ (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup N J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback N π₀) R' ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback N π₀) R') ∧
    (∀ i, ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup N J, R' ≤ ξ i → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback N π₀) (ξ i) R' (c i)) ∧ Desingularization.LogResolution.RegularSystemMonomials.CentersSeparated (_root_.Desingularization.LogRegularModels.normalizedBlowup N J) ξ

end Desingularization.LogResolution.RegularSystemMonomials
