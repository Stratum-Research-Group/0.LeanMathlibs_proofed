import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LaurentMonomialCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LaurentMonomialCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm (IsLaurentMonomial)
universe u

namespace CommonApproximation

noncomputable def chartCoord {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (i : Fin c.n) : K₂ :=
  algebraMap K K₂ ((c.xA i : c.A) : K)

def localMonomialAlgebra {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂) (R' : Subalgebra Λ K₂) : Subalgebra Λ K₂ :=
  Algebra.adjoin Λ (Set.range (fun a : c.A => algebraMap K K₂ (a : K)) ∪
    {m | m ∈ R' ∧ ∃ (a : Fin c.n → ℤ) (b : ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧ IsLaurentMonomial (chartCoord c) T a b m})
end CommonApproximation

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation in
def RadiusTorsorToricChart : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp → MonicPolynomialsHaveRoots Vp →
    ∀ (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (mm : IdealSheaf Λ K₂) (P : UntiltPoint Vp Λ K t) (P' : UntiltPoint Vp Λ K₂ t),
    IsSncDomain F (fun _ => True) V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) mm →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    P ∈ boundaryPoints F V → UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P →
    P' ∈ boundaryPoints F₂ (normalizedBlowup (radiusTorsor F V r₀ T) mm) → P'.seminorm T ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P →
    ∀ (cV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V) (jP : cV.S →+* WittVector p O) (τP : Fin cV.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cV (AlgHom.id Λ K) P jP τP →
    ∀ R' ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R' →
    ∃ c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F₂) (normalizedBlowup (radiusTorsor F V r₀ T) mm),
      R' ∈ spec c''.A ∧
      (∀ l, (∃ (a : Fin cV.n → ℤ) (b : ℤ), (∀ i, i ∉ cV.C.xs → a i = 0) ∧
          IsLaurentMonomial (chartCoord cV) T a b ((c''.xA l : c''.A) : K₂)) ∨
        (l ∉ c''.C.xs ∧ ∃ i, i ∉ cV.C.xs ∧ ((c''.xA l : c''.A) : K₂) = chartCoord cV i)) ∧
      (∃ w, IsUnitIn R' w ∧ ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) * w =
        algebraMap K K₂ ((∏ i, cV.xA i ^ cV.C.α i : cV.A) : K)) ∧
      (∃ w, IsUnitIn R' w ∧ T ^ r₀ * w = algebraMap K K₂ ((∏ i, cV.xA i ^ cV.C.α i : cV.A) : K)) ∧
      ∀ f ∈ c''.A, ∃ b ∈ localMonomialAlgebra cV T R', ∃ d ∈ localMonomialAlgebra cV T R', IsUnitIn R' d ∧ f * d = b

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
