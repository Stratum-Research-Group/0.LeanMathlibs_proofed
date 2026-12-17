import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsRestrictedFrameWithBoundaryImage : Prop := ∀ (A : LocalizedFrame vk) (ξ : Subalgebra vk.integer A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[vk.integer] K')
  (r c : ℕ), ξ ∈ A.variety → IsResidueMap ξ ρ → IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∈ A.F.π ξ →
  (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → ClosureCutOutByCoordinates A.F.π ξ R r c) → IsSemistableWhereRadiusUnit A → A.c.M = [] →
  ∃ (F' : EquivariantVarietyWithBoundary vk K' A.j) (c' : PresentationChain F' F'.X), BoundaryIdealIsPrincipal F' ∧ IsClosureRestriction A.F F' A.c c' ρ A.F.π

def CutConsequencesOfHorizontal : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (π : IdealSheaf vk K)
  (ξ R : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (r c : ℕ), IsEssentiallyFiniteType R → ξ ∈ spec R → IsResidueMap ξ ρ → ClosureCutOutByCoordinates π ξ R r c →
  (1 : K) ∈ π R →
  Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ IsNormal (residueImage ρ R) ∧
  IsSemistableAt (fun _ => {1}) (residueImage ρ R) ∧ (∀ a ∈ monomials π R, ∀ b ∈ monomials π R, IsUnitIn ξ (a / b) → IsUnitIn R (a / b)) ∧
  ∀ (x : Fin r → K) (y : Fin c → K), nonunitsIn ξ = span ξ (Set.range x ∪ Set.range y) → IsMinimalGeneratingSystem ξ (Fin.append x y)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
