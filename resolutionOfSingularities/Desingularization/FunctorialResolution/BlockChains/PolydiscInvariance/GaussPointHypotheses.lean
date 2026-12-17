import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointHypotheses
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointExists : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (w : A.Point), w ∈ A.F.tube A.space → ∃ u, A.c.IsGaussPoint w u

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointMemTube : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (w u : A.Point), w ∈ A.F.tube A.space → A.c.IsGaussPoint w u → u ∈ A.F.tube A.space

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t : Desingularization.LogRegularModels.IdealSheaf k A.K) (y₀ y₁ : Subalgebra k A.K) (C₀ : Desingularization.LogRegularModels.LogCoordinates y₀ (A.uniformizerIdeal y₀))
  (τ₀ : SeriesAlgHom k A.K (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d)), A.IsStable t → y₀ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t → y₁ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t → y₁ ∈ Desingularization.LogRegularModels.spec y₀ →
  IsDeformation τ₀ → IsLogTranslation C₀ 1 τ₀ →
  ∃ (C₁ : Desingularization.LogRegularModels.LogCoordinates y₁ (A.uniformizerIdeal y₁)) (τ₁ : SeriesAlgHom k A.K (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d))
    (cc : (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) → MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) A.K)
    (cc' : (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) → MvPowerSeries (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) A.K),
    IsDeformation τ₁ ∧ IsLogTranslation C₁ 1 τ₁ ∧ HasZeroConstantCoeffIn y₁ cc ∧ HasZeroConstantCoeffIn y₁ cc' ∧ (∀ f, τ₀ f = subst cc (τ₁ f)) ∧
    ∀ f ∈ y₁, τ₁ f = subst cc' (τ₀ f)

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
