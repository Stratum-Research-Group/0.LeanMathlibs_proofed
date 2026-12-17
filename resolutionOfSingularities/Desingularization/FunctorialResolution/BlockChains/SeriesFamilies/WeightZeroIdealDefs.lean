import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientDefs
namespace Desingularization.SemistableReduction.BallFamilies.WallValuations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.wallValuations (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (R₀ : Subalgebra k A.K) :
    Set (Subalgebra k B.K) :=
  {O | IsValuationSubalgebra O ∧ R₀ ≤ O.comap i ∧ μ ∈ O ∧
    Desingularization.LogRegularModels.spanIn O (i '' Desingularization.LogRegularModels.pullback A.space a R₀) = Desingularization.LogRegularModels.spanIn O ((fun y => μ ^ M * i y) '' Desingularization.LogRegularModels.pullback A.space b R₀)}

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  fun R₀ => {h | h ∈ R₀ ∧ ∀ O ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.wallValuations A B i μ M a b R₀, i h ∈ powIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) M O}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealIsCoherent : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealKept : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b, ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R p → PreservesCoeffs p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealCosupported : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ) A.uniformizerIdeal

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WallQuotientMemBlowupWeightZero : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, ∀ R₀ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b, Desingularization.LogRegularModels.Dominates (R'.comap i) R₀ →
    ∃ s ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀, s ≠ 0 ∧ R'.comap i ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R₀ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀) s)
end Desingularization.SemistableReduction.BallFamilies.WallValuations
