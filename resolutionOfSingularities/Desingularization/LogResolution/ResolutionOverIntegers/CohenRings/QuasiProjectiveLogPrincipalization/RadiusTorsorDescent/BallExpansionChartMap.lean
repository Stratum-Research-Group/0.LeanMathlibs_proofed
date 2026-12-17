import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FormalExpansionBallCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def BallExpansionChartMapWithCoordinateBound : Prop :=
  MonicPolynomialsHaveRoots Vp →
  ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I →
    IsOpenSubspace W (normalizedBlowup V I) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) →
      ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
        (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
        c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
        IsChartLift c' (AlgHom.id Λ K) P j' τ' →
        ∀ (τ : Fin c.n → O) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C (j'.comp L.Φ) τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C (j'.comp L.Φ) J → ∀ ρ : O, (Vp.v ρ : ℝ) = r →
        ∃ ι : (c'.S ⧸ Ideal.span {c'.C.definingEquation p}) →+* (MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))}),
          (∀ s : c.S, ι (Ideal.Quotient.mk _ (L.Φ s)) = Ideal.Quotient.mk _ (rescaleByTeichmuller ρ (J s))) ∧
          (∀ (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)), Ideal.Quotient.mk _ g = ι (Ideal.Quotient.mk _ s) →
            MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {j' (c'.C.definingEquation p)}) ∧
          ∀ i ∈ c'.C.xs, ∀ (ε : Fin c.n → O)
            (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
            (g : MvPowerSeries (Fin c.n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ →
            Ideal.Quotient.mk _ g = ι (Ideal.Quotient.mk _ (c'.C.coord i)) →
            untiltNorm Vp (ψ (rescaleByTeichmuller ρ (J (c.C.definingEquation p)))) (ψ g - j' (c'.C.coord i)) ≤ Vp.v (τ' i)

def BallExpansionChartMapExists : Prop :=
  MonicPolynomialsHaveRoots Vp →
  ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I →
    IsOpenSubspace W (normalizedBlowup V I) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) →
      ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
        (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
        c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
        IsChartLift c' (AlgHom.id Λ K) P j' τ' →
        ∀ (τ : Fin c.n → O) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C (j'.comp L.Φ) τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C (j'.comp L.Φ) J → ∀ ρ : O, (Vp.v ρ : ℝ) = r →
        ∃ ι : (c'.S ⧸ Ideal.span {c'.C.definingEquation p}) →+* (MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))}),
          (∀ s : c.S, ι (Ideal.Quotient.mk _ (L.Φ s)) = Ideal.Quotient.mk _ (rescaleByTeichmuller ρ (J s))) ∧
          ∀ (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)), Ideal.Quotient.mk _ g = ι (Ideal.Quotient.mk _ s) →
            MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {j' (c'.C.definingEquation p)}

def IdealNormPosOfConstantOnBall : Prop :=
  MonicPolynomialsHaveRoots Vp →
  ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I →
    IsOpenSubspace W (normalizedBlowup V I) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) → 0 < untiltIdealNorm V I P
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
