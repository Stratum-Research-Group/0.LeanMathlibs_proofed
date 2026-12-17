import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable (k : Type u) [Field k]
def ExistsLiftToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ}
  (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'),
  η.R = ⊤ → η₁.R = ⊤ → IsPoint R → η.HasCenter R → η₁.HasCenter R → IsDeformation τ → PreservesCoeffs τ R → (∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ f)) →
  IsPureTranscendentalExtension i v → (∀ a, 0 < c a ∧ c a < 1) → IsGaussExtension i v c η η' → IsGaussExtension i v c η₁ η₁' →
  ∃ (R' : Subalgebra k K') (τ' : SeriesAlgHom k K' σ), IsPoint R' ∧ η'.HasCenter R' ∧ η₁'.HasCenter R' ∧
    R' ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v)) ∧ Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ IsDeformation τ' ∧ ExtendsFixing i v τ τ' ∧
    PreservesCoeffs τ' R' ∧ ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (τ' f)
end Desingularization.SemistableReduction.SingularLocusIdeals
