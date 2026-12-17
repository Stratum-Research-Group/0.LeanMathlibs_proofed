import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TranscendentalExtensionLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor)
universe u

namespace RelativeCloseness
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsLaurentMonomialEq {n : ℕ} (x : Fin n → WittVector p O) (cc : WittVector p O) (a : Fin n → ℤ) (b : ℤ)
    (y : WittVector p O) : Prop :=
  y * ((∏ i, x i ^ (-a i).toNat) * cc ^ (-b).toNat) = (∏ i, x i ^ (a i).toNat) * cc ^ b.toNat

def CoordsAreLaurentMonomials {n n'' : ℕ} {S S'' : Type u} [CommRing S] [CommRing S''] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'')
    (j j' : S →+* WittVector p O) (j'' j''' : S'' →+* WittVector p O) (cc : WittVector p O) : Prop :=
  ∀ l, (∃ (a : Fin n → ℤ) (b : ℤ), (∀ i, i ∉ C.xs → a i = 0) ∧
      IsLaurentMonomialEq (fun i => j (C.coord i)) cc a b (j'' (C''.coord l)) ∧ IsLaurentMonomialEq (fun i => j' (C.coord i)) cc a b (j''' (C''.coord l))) ∨
    (l ∉ C''.xs ∧ ∃ m, m ∉ C.xs ∧ j'' (C''.coord l) = j (C.coord m) ∧ j''' (C''.coord l) = j' (C.coord m))
end RelativeCloseness

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def RadiusTorsorChartWithLifts : Prop :=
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
    ∀ (Q : UntiltPoint Vp Λ K t) (Q' : UntiltPoint Vp Λ K₂ t) (c : O),
      UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) Q' Q →
      Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) Q.R : Subalgebra Λ K₂) : Set K₂) ∪ {T}) ≤ Q'.R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P' T c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt Q' T c →
    ∀ (cV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V) (jP jQ : cV.S →+* WittVector p O) (τP τQ : Fin cV.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cV (AlgHom.id Λ K) P jP τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cV (AlgHom.id Λ K) Q jQ τQ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp cV.C jP jQ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cV.C jP jQ < 1 →
      ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F₂) (normalizedBlowup (radiusTorsor F V r₀ T) mm)) (j'' j''' : c''.S →+* WittVector p O)
        (τ'' τ''' : Fin c''.n → O),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c'' (AlgHom.id Λ K₂) P' j'' τ'' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c'' (AlgHom.id Λ K₂) Q' j''' τ''' ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c''.C j'' j''' ∧
        RelativeCloseness.CoordsAreLaurentMonomials cV.C c''.C jP jQ j'' j''' (WittVector.teichmuller p c)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
