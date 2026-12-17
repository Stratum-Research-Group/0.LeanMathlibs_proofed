import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DescentIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def wallValuationRings (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (R₀ : Subalgebra vk.integer A.K) :
    Set (Subalgebra vk.integer B.K) :=
  {O | IsValuationSubalgebra O ∧ R₀ ≤ O.comap (i.restrictScalars vk.integer) ∧ μ ∈ O ∧
    span O (i '' pullback A.variety a R₀) = span O ((fun y => μ ^ M * i y) '' pullback A.variety b R₀)}

def descentIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K) : IdealSheaf vk A.K :=
  fun R₀ => {h | h ∈ R₀ ∧ ∀ O ∈ wallValuationRings A B i μ M a b R₀, i h ∈ idealPow (pullback B.variety Ξ) M O}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def DescentIdealIsCoherent : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → IsCoherentIdealSheaf (wallQuotientOpen A N M a b) (descentIdeal A B i μ M a b Ξ)

def PresentationsPreserveDescentIdeal : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  ∀ R ∈ wallQuotientOpen A N M a b, ∀ p, IsMember A.c R p → MapsCoeffsInto p.τ (descentIdeal A B i μ M a b Ξ R)

def DescentIdealCosupported : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → IsCosupportedIn (wallQuotientOpen A N M a b) (descentIdeal A B i μ M a b Ξ) A.boundaryIdeal

def QuotientMemBlowupOfDescentIdeal : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  ∀ R' ∈ wall A B i μ M a b Ξ, ∀ R₀ ∈ wallQuotientOpen A N M a b, Dominates (R'.comap (i.restrictScalars vk.integer)) R₀ →
    ∃ s ∈ descentIdeal A B i μ M a b Ξ R₀, s ≠ 0 ∧ R'.comap (i.restrictScalars vk.integer) ∈ spec (normalizedBlowupChart R₀ (descentIdeal A B i μ M a b Ξ R₀) s)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DescentIdeals
