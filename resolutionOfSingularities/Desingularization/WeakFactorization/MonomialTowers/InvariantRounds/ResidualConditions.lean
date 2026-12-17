import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def PrincipalMonomialFamily (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J t) ∧ ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J t) R

def ResidualSpansAgree (π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R' R : Subalgebra k K) : Prop :=
  ∀ (P' : LogMonomialPresentation π' II' R') (P : LogMonomialPresentation π II R),
    _root_.Desingularization.LogRegularModels.spanIn R' (monomial P'.coordinates '' residualExponents P') = _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' residualExponents P)

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ResidualSpansGloballyMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ∃ (N : ℕ) (m : Fin N → ℕ) (J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    (∀ α, PrincipalMonomialFamily X π (J α)) ∧
    ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → ∃ α, ∀ P : LogMonomialPresentation π II R, _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P) = sumIdeal (J α) R

def ResidualSpansLocallyFinite : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → ∃ (A : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A ∧ Desingularization.LogRegularModels.spec A ⊆ X ∧ R ∈ Desingularization.LogRegularModels.spec A ∧
    S.Finite ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, InNonMonomialLocus π II ρ₀ R' → S ⊆ _root_.Desingularization.LogRegularModels.monomials π R' ∧
      ∀ P : LogMonomialPresentation π II R', _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' residualExponents P) = _root_.Desingularization.LogRegularModels.spanIn R' S

def ResidualSpansUnderBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → IsPermissibleCenter X π C → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π C → (∀ R ∈ X, (1 : K) ∉ C R → BoundaryCenter π C R) →
  RoundInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ ∧
  ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ R' →
    ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ InNonMonomialLocus π II ρ₀ R ∧ ResidualSpansAgree π II (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' R

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
