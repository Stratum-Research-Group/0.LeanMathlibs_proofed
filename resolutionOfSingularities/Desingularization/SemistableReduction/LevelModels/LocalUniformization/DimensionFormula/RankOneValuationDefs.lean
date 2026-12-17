import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k]

def LocalizationHeightLeOneIsRankOne (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsPoint R → ∀ (P : Ideal R) [P.IsPrime],
    P.height ≤ 1 → P ≠ ⊥ → IsRankOneValuation (localizationAt R P)

def ChartMinimalPrimesSpanFinite (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}, IsAffineChart A → ∀ f : A,
    (Ideal.span {f}).minimalPrimes.Finite

def PrincipalIdealTheoremAtPoint (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsPoint R → ∀ (f : R), f ≠ 0 →
    ∀ P ∈ (Ideal.span {f}).minimalPrimes, P.height ≤ 1

def PointEqInterHeightOneLocalizations (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {x : K}, IsPoint R →
    (∀ P : Ideal R, P.IsPrime → P.height = 1 → x ∈ localizationAt R P) → x ∈ R

def DominatedByRankOneValuation (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra vk.integer K} {S : Set K}, IsPoint R → R ≠ ⊤ → IsValuationSubalgebra O →
    Dominates O R → S.Finite → S ⊆ nonunitsIn O → ∃ O', IsValuationSubalgebra O' ∧ IsRankOneValuation O' ∧ Dominates O' R ∧ S ⊆ nonunitsIn O'

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
