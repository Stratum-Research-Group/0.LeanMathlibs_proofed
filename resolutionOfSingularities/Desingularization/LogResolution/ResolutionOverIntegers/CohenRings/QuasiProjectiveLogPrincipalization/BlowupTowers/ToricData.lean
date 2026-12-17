import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataAtTorsorBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm (IsLaurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra (adjoinInv)
universe u

namespace LaurentMonomials
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation

noncomputable def laurentMonomial {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂) (e : (Fin c.n → ℤ) × ℤ) : K₂ :=
  (∏ i, chartCoord c i ^ e.1 i) * T ^ e.2

def IsToricData {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {s' k : ℕ} (q : Fin s' → (Fin c.n → ℤ) × ℤ) (w : Fin k → (Fin c.n → ℤ) × ℤ) : Prop :=
  (∀ l i, i ∉ c.C.xs → (q l).1 i = 0) ∧ (∀ m i, i ∉ c.C.xs → (w m).1 i = 0) ∧
  (∀ e : (Fin c.n → ℤ) × ℤ, (∀ i, i ∉ c.C.xs → e.1 i = 0) →
    ∃! uv : (Fin s' → ℤ) × (Fin k → ℤ), e = ∑ l, uv.1 l • q l + ∑ m, uv.2 m • w m) ∧
  (∀ i ∈ c.C.xs, ∃ (u : Fin s' → ℕ) (v : Fin k → ℤ),
    ((Pi.single i 1 : Fin c.n → ℤ), (0 : ℤ)) = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m) ∧
  ∃ (u : Fin s' → ℕ) (v : Fin k → ℤ), (∀ l, 1 ≤ u l) ∧
    ((fun i => (c.C.α i : ℤ)), (0 : ℤ)) = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m

noncomputable def monomialAlgebra {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂) {s' k : ℕ} (q : Fin s' → (Fin c.n → ℤ) × ℤ)
    (w : Fin k → (Fin c.n → ℤ) × ℤ) : Subalgebra Λ K₂ :=
  Algebra.adjoin Λ (Set.range (fun a : c.A => algebraMap K K₂ (a : K)) ∪ Set.range (fun l => laurentMonomial c T (q l)) ∪
    Set.range (fun m => laurentMonomial c T (w m)) ∪ Set.range (fun m => laurentMonomial c T (-w m)))

noncomputable def boundaryMonomial {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) : K₂ :=
  algebraMap K K₂ ((∏ i, c.xA i ^ c.C.α i : c.A) : K)
end LaurentMonomials

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials in
def ToricBaseChangeChartExists : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂),
    Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
    ∀ (s' k : ℕ) (q : Fin s' → (Fin c.n → ℤ) × ℤ) (w : Fin k → (Fin c.n → ℤ) × ℤ), IsToricData c q w →
    ∀ d₀ : K₂, d₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w → d₀ ≠ 0 →
    ∀ (π₂ : IdealSheaf Λ K₂) (U₂ : PointSpace Λ K₂),
      (∀ R ∈ spec (adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) d₀), R ∈ U₂ ∧ π₂ R = spanIn R {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c}) →
    ∃ c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₂ U₂,
      c''.A = adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) d₀ ∧
      (∀ l, (∃ (a : Fin c.n → ℤ) (b : ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧
          ((c''.xA l : c''.A) : K₂) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (a, b)) ∨
        (l ∉ c''.C.xs ∧ ∃ i, i ∉ c.C.xs ∧ ((c''.xA l : c''.A) : K₂) = chartCoord c i)) ∧
      ∃ w₀ ∈ c''.A, w₀ ≠ 0 ∧ w₀⁻¹ ∈ c''.A ∧
        ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) * w₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials in
def RadiusTorsorLocallyToric : Prop := FrobeniusLiftBase Λ p κ red s t φ →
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
    ∃ (s' k : ℕ) (q : Fin s' → (Fin cV.n → ℤ) × ℤ) (w : Fin k → (Fin cV.n → ℤ) × ℤ) (d₀ : K₂),
      IsToricData cV q w ∧ d₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w ∧ d₀ ≠ 0 ∧ R' ∈ spec (adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w) d₀) ∧
      (∀ R ∈ spec (adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w) d₀), R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm ∧
        frameBoundaryIdeal F₂ R = spanIn R {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial cV}) ∧
      ∃ w₁, IsUnitIn R' w₁ ∧ T ^ r₀ * w₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial cV

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
