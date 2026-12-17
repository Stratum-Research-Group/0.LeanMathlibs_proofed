import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def wallValuationRings (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (R₀ : Subalgebra k A.K) :
    Set (Subalgebra k B.K) :=
  {O | IsValuationSubalgebra O ∧ R₀ ≤ O.comap i ∧ μ ∈ O ∧
    spanIn O (i '' pullback A.space a R₀) = spanIn O ((fun y => μ ^ M * i y) '' pullback A.space b R₀)}

def descentIdeal (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K) : IdealSheaf k A.K :=
  fun R₀ => {h | h ∈ R₀ ∧ ∀ O ∈ wallValuationRings A B i μ M a b R₀, i h ∈ powIdeal (pullback B.space Ξ) M O}
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def DescentIdealIsCoherent : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → IsCoherentIdeal (quotientOpen A N M a b) (descentIdeal A B i μ M a b Ξ)

def DescentIdealPreserved : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R ∈ quotientOpen A N M a b, ∀ p, IsMember A.c R p → Preserves p.τ (descentIdeal A B i μ M a b Ξ R)

def DescentIdealCosupported : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → IsCosupportedIn (quotientOpen A N M a b) (descentIdeal A B i μ M a b Ξ) A.boundaryIdeal

def QuotientPointMemBlowup : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R' ∈ wall A B i μ M a b Ξ, ∀ R₀ ∈ quotientOpen A N M a b, Dominates (R'.comap i) R₀ →
    ∃ s ∈ descentIdeal A B i μ M a b Ξ R₀, s ≠ 0 ∧ R'.comap i ∈ spec (normalizedBlowupChart R₀ (descentIdeal A B i μ M a b Ξ R₀) s)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals
