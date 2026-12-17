import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientDefs
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
namespace Desingularization.SemistableReduction.BallFamilies.WallValuations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def wallValuations (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (R₀ : Subalgebra k A.K) :
    Set (Subalgebra k B.K) :=
  {O | IsValuationSubalgebra O ∧ R₀ ≤ O.comap i ∧ μ ∈ O ∧
    Desingularization.LogRegularModels.spanIn O (i '' Desingularization.LogRegularModels.pullback A.space a R₀) = Desingularization.LogRegularModels.spanIn O ((fun y => μ ^ M * i y) '' Desingularization.LogRegularModels.pullback A.space b R₀)}

def weightZeroIdeal (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  fun R₀ => {h | h ∈ R₀ ∧ ∀ O ∈ wallValuations A B i μ M a b R₀, i h ∈ powIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) M O}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def WeightZeroIdealIsCoherent : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → Desingularization.LogRegularModels.IsCoherentIdeal (wallQuotientOpen A N M a b) (weightZeroIdeal A B i μ M a b Ξ)

def WeightZeroIdealKept : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R ∈ wallQuotientOpen A N M a b, ∀ p, IsMember A.c R p → PreservesCoeffs p.τ (weightZeroIdeal A B i μ M a b Ξ R)

def WeightZeroIdealCosupported : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → Desingularization.LogRegularModels.IsCosupportedIn (wallQuotientOpen A N M a b) (weightZeroIdeal A B i μ M a b Ξ) A.uniformizerIdeal

def WallQuotientMemBlowupWeightZero : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R' ∈ wall A B i μ M a b Ξ, ∀ R₀ ∈ wallQuotientOpen A N M a b, Desingularization.LogRegularModels.Dominates (R'.comap i) R₀ →
    ∃ s ∈ weightZeroIdeal A B i μ M a b Ξ R₀, s ≠ 0 ∧ R'.comap i ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R₀ (weightZeroIdeal A B i μ M a b Ξ R₀) s)
end Desingularization.SemistableReduction.BallFamilies.WallValuations
