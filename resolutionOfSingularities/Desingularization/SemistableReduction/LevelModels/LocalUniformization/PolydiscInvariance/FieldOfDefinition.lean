import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ContractionFGOfConstantMem : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {z ξ : Subalgebra vk.integer K}, IsPoint z → IsPoint ξ → z ≤ ξ →
  (∀ c : k, vk c < 1 → algebraMap k K c ∈ nonunitsIn ξ) →
  ∀ S : Set K, S.Finite → S ⊆ ξ → (∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ span ξ S) →
  ∃ T : Set K, T.Finite ∧ {f | f ∈ z ∧ f ∈ span ξ S} = span z T

def EtaleSeriesHaveCoeffsInFieldOfDefinition : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (A : Subalgebra vk.integer K)
    (B : Subalgebra vk.integer (MvPowerSeries σ K)) (s : MvPolynomial σ A →+* B), IsAffineChart A →
  (∀ b ∈ B, HasCoeffsIn (A : Set K) b) → (∀ i, (s (MvPolynomial.X i) : MvPowerSeries σ K) = X i) →
  (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries σ K) = C (a : K)) → s.Etale → ∀ b ∈ B, HasCoeffsInFieldOfDefinition vk (b : MvPowerSeries σ K)

def ExistsFieldOfDefinition : Prop := ∀ {K : Type u} [Field K] [Algebra k K], Algebra.EssFiniteType k K → ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
