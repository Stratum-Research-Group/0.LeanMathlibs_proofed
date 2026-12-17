import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]
def PreservesCoeffsAfterScaling : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) (R B R₁ : Subalgebra k K) (p j : K) (N : ℕ) (T : Set K), IsDeformation τ →
  PreservesCoeffs τ R → p ∈ R → j ∈ R → j ≠ 0 → p ^ N / j ∈ R₁ → T.Finite → (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ R) →
  B = Algebra.adjoin k ((R : Set K) ∪ T) → IsLocalizationOf B R₁ → ∃ M₀ : ℕ, ∀ M ≥ M₀, PreservesCoeffs (rescaleSeries (fun _ => p ^ M) τ) R₁
end Desingularization.SemistableReduction.CubeTranslations
