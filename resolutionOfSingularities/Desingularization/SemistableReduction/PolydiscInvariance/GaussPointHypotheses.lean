import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def SeriesCommuteSwapsWeightedBound : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ']
  (R : Subalgebra k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K σ') (f : K) (r t : ℝ),
  w.HasCenter R → 0 ≤ r → r ≤ 1 → IsDeformation τ₁ → IsDeformation τ₂ → PreservesCoeffs τ₁ R → PreservesCoeffs τ₂ R → f ∈ R → SeriesCommute R τ₁ τ₂ →
  IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (compExpand τ₂ τ₁ f) t → IsBoundedOnPolydisc w (Sum.elim (fun _ => 1) (fun _ => r)) (compExpand τ₁ τ₂ f) t

def GaussPointExists : Prop := ∀ (A : LocalizedFrame k) (w : A.Point), w ∈ A.F.tube A.space → ∃ u, A.c.IsGaussPoint w u

def GaussPointMemTube : Prop := ∀ (A : LocalizedFrame k) (w u : A.Point), w ∈ A.F.tube A.space → A.c.IsGaussPoint w u → u ∈ A.F.tube A.space

def TaylorMapsSubstituteAtGeneralization : Prop := ∀ (A : LocalizedFrame k) (t : Desingularization.LogRegularModels.IdealSheaf k A.K) (y₀ y₁ : Subalgebra k A.K) (C₀ : Desingularization.LogRegularModels.LogCoordinates y₀ (A.uniformizerIdeal y₀))
  (τ₀ : SeriesAlgHom k A.K (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d)), A.IsStable t → y₀ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t → y₁ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t → y₁ ∈ Desingularization.LogRegularModels.spec y₀ →
  IsDeformation τ₀ → IsLogTranslation C₀ 1 τ₀ →
  ∃ (C₁ : Desingularization.LogRegularModels.LogCoordinates y₁ (A.uniformizerIdeal y₁)) (τ₁ : SeriesAlgHom k A.K (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d))
    (cc : (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) → MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) A.K)
    (cc' : (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) → MvPowerSeries (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) A.K),
    IsDeformation τ₁ ∧ IsLogTranslation C₁ 1 τ₁ ∧ HasZeroConstantCoeffIn y₁ cc ∧ HasZeroConstantCoeffIn y₁ cc' ∧ (∀ f, τ₀ f = subst cc (τ₁ f)) ∧
    ∀ f ∈ y₁, τ₁ f = subst cc' (τ₀ f)

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
