import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Classical

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def emptyResidualLocus (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Set (Subalgebra k K) :=
  {R | R ∈ X ∧ InNonMonomialLocus π II ρ₀ R ∧ ∃ P : LogMonomialPresentation π II R, residualExponents P = ∅}

def emptyResidualCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ X, R ≤ R' → R' ∈ emptyResidualLocus X π II ρ₀ → f ∈ _root_.Desingularization.LogRegularModels.nonUnits R'}

noncomputable def singleBlowupTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hC : IsPermissibleCenter X π C) : BlowupTower X π where
  length := 1
  spaces := fun i => if (i : ℕ) = 0 then X else _root_.Desingularization.LogRegularModels.normalizedBlowup X C
  divisors := fun i => if (i : ℕ) = 0 then π else _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)
  centers := fun _ => C
  space_zero := by simp
  divisor_zero := by simp
  blowup := fun i => by fin_cases i; simp
  boundary := fun i => by fin_cases i; simp
  permissible := fun i => by fin_cases i; simpa using hC

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def EmptyResidualLocusClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → _root_.Desingularization.LogRegularModels.IsOpenSubspace {R | R ∈ X ∧ R ∉ emptyResidualLocus X π II ρ₀} X

def EmptyResidualLocusDescription : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ∀ R ∈ emptyResidualLocus X π II ρ₀, ∀ P : LogMonomialPresentation π II R, residualExponents P = ∅ →
    ∀ R' ∈ X, R ≤ R' → (R' ∈ emptyResidualLocus X π II ρ₀ ↔ ∀ j ∈ hullIndices P, P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.nonUnits R')

def EmptyResidualCenterPermissible : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → IsPermissibleCenter X π (emptyResidualCenter X π II ρ₀)

def EmptyResidualCenterTransverse : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (_root_.Desingularization.LogRegularModels.pullback X II)) (emptyResidualCenter X π II ρ₀)

def EmptyResidualCenterHasCoordinates : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ∀ R ∈ X, (1 : K) ∉ emptyResidualCenter X π II ρ₀ R → CoordinatesFor π (_root_.Desingularization.LogRegularModels.pullback X II) (emptyResidualCenter X π II ρ₀) R

def EmptyResidualCenterBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → RoundInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X (emptyResidualCenter X π II ρ₀)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ ∧
    ResidualExponentsNonempty (_root_.Desingularization.LogRegularModels.normalizedBlowup X (emptyResidualCenter X π II ρ₀)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
