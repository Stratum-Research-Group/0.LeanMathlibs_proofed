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

def StrictlyStablePropertiesCoherentRadicalClosure : Prop := ∀ (A : LocalizedFrame vk),
  (∀ J, IsCoherentIdealSheaf A.variety J → IsCosupportedIn A.variety J A.F.π → IsStrictlyStable A.c J → A.IsStableIdeal J) ∧
  (∀ J, A.IsStableIdeal J → A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J)) ∧ (∀ J, IsStablePrincipalIdeal A J → IsStrictlyStable A.c J) ∧ IsStrictlyStable A.c oneIdeal ∧
  (∀ I J, IsStrictlyStable A.c I → IsStrictlyStable A.c J → IsStrictlyStable A.c (idealMul I J) ∧ IsStrictlyStable A.c (idealAdd I J) ∧ ∀ n, IsStrictlyStable A.c (idealPow I n)) ∧
  (∀ r (E : Fin r → IdealSheaf vk A.K), (∀ i, IsStrictlyStable A.c (E i)) → IsStrictlyStable A.c (idealSum E)) ∧
  (∀ ξ ∈ A.variety, (∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → MapsCoeffsInto p.τ (nonunitsIn ξ)) → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.variety, ∀ J, IsStrictlyStable A.c J → J ξ ⊆ ξ → radical ξ (J ξ) = nonunitsIn ξ → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.variety, IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∉ A.F.π ξ → ∃ J, IsCoherentIdealSheaf A.variety J ∧ ∀ R ∈ A.variety, radical R (J R) = closureIdeal ξ R) ∧
  ∀ J, IsCoherentIdealSheaf A.variety J → IsStrictlyStable A.c J → A.F.G.IsHomogeneousIdeal A.variety J ∧ ∀ M, A.IsStableIdeal (idealAdd J (idealPow A.F.π M))
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
