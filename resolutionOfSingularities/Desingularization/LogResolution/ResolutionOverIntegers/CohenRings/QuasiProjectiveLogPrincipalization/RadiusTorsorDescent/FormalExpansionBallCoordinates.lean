import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DistinguishedBallCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def ToricLogLiftExistsAtPoint : Prop :=
  ∀ (V : PointSpace Λ K) (m : IdealSheaf Λ K), IsSncInvariantOpen F V → IsCoherentIdeal V m → F.G.IsHomogeneousIdeal V m →
    (∀ R ∈ V, IsMonomialIdealAt (frameBoundaryIdeal F) m R) → (∀ R ∈ normalizedBlowup V m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ R' ∈ normalizedBlowup V m, (1 : K) ∉ frameBoundaryIdeal F R' → ∀ R ∈ V, Dominates R' R →
    ∃ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (frameBoundaryIdeal F) V) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (frameBoundaryIdeal F) (normalizedBlowup V m)) (h : c.n = c'.n)
      (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift F.p c.C c'.C),
      R ∈ spec c.A ∧ R' ∈ spec c'.A ∧ c.A ≤ c'.A ∧
      (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧
      (∀ i, i ∈ c.C.xs ↔ Fin.cast h i ∈ c'.C.xs) ∧
      (∀ i, i ∉ c.C.xs → L.Φ (c.C.coord i) = c'.C.coord (Fin.cast h i)) ∧
      (∀ i, i ∈ c.C.xs → L.Φ (c.C.coord i) = ∏ l, c'.C.coord l ^ L.a i l) ∧
      IsUnit (Matrix.det (Matrix.of fun i k : Fin c.n =>
        if i ∈ c.C.xs then (L.a i (Fin.cast h k) : ℤ) else if i = k then (1 : ℤ) else 0))
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def BallCoordinatesExistForFormalExpansion : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I →
    IsOpenSubspace W (normalizedBlowup V I) → ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I P) →
      ∀ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) W) (_h : c.n = c'.n)
        (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
        (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O)
        (J' : c'.S →+* MvPowerSeries (Fin c'.n) (WittVector p O))
        (E : Fin c.n → MvPowerSeries (Fin c'.n) (WittVector p O)),
        c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c' (AlgHom.id Λ K) P j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c'.C j' J' →
        (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
        (∀ i, J' (L.Φ (c.C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (c.C.coord i))) +
          algebraMap (WittVector p O) _ (j' (L.Φ (c.C.logFactor i))) * E i) →
        ∀ (τ : Fin c.n → O) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C (j'.comp L.Φ) τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C (j'.comp L.Φ) J →
        ∀ ρ : O, (Vp.v ρ : ℝ) = r →
        ∃ Θ : Fin c'.n → MvPowerSeries (Fin c.n) (WittVector p O),
          (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) ∧
          ∀ i, MvPowerSeries.subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) *
            MvPowerSeries.X i ∈ Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))}
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
