import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def CommuteMovesBounded : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ']
  (R : Subalgebra k K) (w : SeminormPoint k K) (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ') (f : K) (r t : ℝ),
  w.HasCenterOn R → 0 ≤ r → r ≤ 1 → IsConstantCoeffSection τ₁ → IsConstantCoeffSection τ₂ → Preserves τ₁ R → Preserves τ₂ R → f ∈ R → SeriesCommute R τ₁ τ₂ →
  IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (compExpansion τ₂ τ₁ f) t → IsBoundedOnPolydisc w (Sum.elim (fun _ => 1) (fun _ => r)) (compExpansion τ₁ τ₂ f) t

def ExistsGaussPoint : Prop := ∀ (A : LocalizedFrame k) (w : A.Point), w ∈ A.F.tube A.space → ∃ u, A.c.IsGaussPoint w u

def GaussPointMemTube : Prop := ∀ (A : LocalizedFrame k) (w u : A.Point), w ∈ A.F.tube A.space → A.c.IsGaussPoint w u → u ∈ A.F.tube A.space

def TaylorMapsSubstitute : Prop := ∀ (A : LocalizedFrame k) (t : IdealSheaf k A.K) (y₀ y₁ : Subalgebra k A.K) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀))
  (τ₀ : PowerSeriesHom k A.K (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d)), A.IsStable t → y₀ ∈ normalizedBlowup A.space t → y₁ ∈ normalizedBlowup A.space t → y₁ ∈ spec y₀ →
  IsConstantCoeffSection τ₀ → IsLogTaylorTranslation C₀ 1 τ₀ →
  ∃ (C₁ : LogCoordinates y₁ (A.boundaryIdeal y₁)) (τ₁ : PowerSeriesHom k A.K (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d))
    (cc : (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) → MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) A.K)
    (cc' : (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) → MvPowerSeries (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) A.K),
    IsConstantCoeffSection τ₁ ∧ IsLogTaylorTranslation C₁ 1 τ₁ ∧ HasZeroConstantCoeffIn y₁ cc ∧ HasZeroConstantCoeffIn y₁ cc' ∧ (∀ f, τ₀ f = subst cc (τ₁ f)) ∧
    ∀ f ∈ y₁, τ₁ f = subst cc' (τ₀ f)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
