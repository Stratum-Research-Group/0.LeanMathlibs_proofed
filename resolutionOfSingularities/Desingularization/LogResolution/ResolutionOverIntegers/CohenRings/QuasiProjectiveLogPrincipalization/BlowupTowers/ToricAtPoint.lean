import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials in
def RadiusTorsorChartExists : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (mm : IdealSheaf Λ K₂), F₂.p = p → BoundaryContainsParameters F₂ t →
    IsSncDomain F (fun _ => True) V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) mm →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    ∀ (cV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V), ∀ z ∈ spec cV.A, ∀ R' ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm,
    ∀ W' : Subalgebra Λ K₂, (∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R' →
      Dominates (W'.comap (IsScalarTower.toAlgHom Λ K K₂)) z →
    ∃ A₁ : Subalgebra Λ K₂, A₁.FG ∧ R' ∈ spec A₁ ∧
      ∀ R ∈ spec A₁, R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm ∧ frameBoundaryIdeal F₂ R = spanIn R {boundaryMonomial cV}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials in
def RadiusTorsorToricAtPoint : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (mm : IdealSheaf Λ K₂), F₂.p = p → BoundaryContainsParameters F₂ t →
    IsSncDomain F (fun _ => True) V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) mm →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    ∀ (cV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V), ∀ z ∈ spec cV.A, ∀ R' ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm,
    ∀ W' : Subalgebra Λ K₂, (∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R' →
      Dominates (W'.comap (IsScalarTower.toAlgHom Λ K K₂)) z →
    ∃ (s' k : ℕ) (q : Fin s' → (Fin cV.n → ℤ) × ℤ) (w : Fin k → (Fin cV.n → ℤ) × ℤ),
      IsToricData cV q w ∧ R' ∈ spec (monomialAlgebra cV T q w) ∧ ∃ w₁, IsUnitIn R' w₁ ∧ T ^ r₀ * w₁ = boundaryMonomial cV

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
