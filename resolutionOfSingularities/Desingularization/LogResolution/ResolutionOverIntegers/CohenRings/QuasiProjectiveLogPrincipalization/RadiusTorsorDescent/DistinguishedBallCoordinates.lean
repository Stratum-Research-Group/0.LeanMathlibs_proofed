import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def JacobianNormsReadOnTowerCharts : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V W W₂ : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsSncInvariantOpen F W₂ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W₂ W → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W₂, ∀ a b, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) W W₂ P b →
    ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c₁ : ZariskiChart p (frameBoundaryIdeal F) W) (c₂ : ZariskiChart p (frameBoundaryIdeal F) W₂) (h₁ : c.n = c₁.n)
      (h₂ : c₁.n = c₂.n) (L₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c₁.C) (L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₁.C c₂.C)
      (j₂ : c₂.S →+* WittVector p O) (τ₂ : Fin c₂.n → O)
      (J₂ : c₂.S →+* MvPowerSeries (Fin c₂.n) (WittVector p O))
      (J₁ : c₁.S →+* MvPowerSeries (Fin c₁.n) (WittVector p O))
      (E₁ : Fin c.n → MvPowerSeries (Fin c₁.n) (WittVector p O))
      (E₂ : Fin c₁.n → MvPowerSeries (Fin c₂.n) (WittVector p O)),
      c.A ≤ c₁.A ∧ c₁.A ≤ c₂.A ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c₁.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L₁.Φ s) = c₁.fch.ι ⟨a, ha'⟩) ∧
      (∀ (a : K) (ha : a ∈ c₁.A) (ha' : a ∈ c₂.A) (s : c₁.S), Ideal.Quotient.mk _ s = c₁.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L₂.Φ s) = c₂.fch.ι ⟨a, ha'⟩) ∧
      IsChartLift c₂ (AlgHom.id Λ K) P j₂ τ₂ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c₂.C j₂ J₂ ∧
      (∀ i, MvPowerSeries.constantCoeff (E₁ i) = 0) ∧ (∀ l, MvPowerSeries.constantCoeff (E₂ l) = 0) ∧
      (∀ i, J₁ (L₁.Φ (c.C.coord i)) = algebraMap (WittVector p O) _ (j₂ (L₂.Φ (L₁.Φ (c.C.coord i)))) +
        algebraMap (WittVector p O) _ (j₂ (L₂.Φ (L₁.Φ (c.C.logFactor i)))) * E₁ i) ∧
      (∀ s, MvPowerSeries.subst E₂ (J₁ s) = J₂ (L₂.Φ s)) ∧
      a = (untiltNorm Vp (j₂ (L₂.Φ (c₁.C.definingEquation p))) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₁ E₁) : ℝ) ∧
      b = (untiltNorm Vp (j₂ (c₂.C.definingEquation p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₂ E₂) : ℝ)

def BallCoordinatesExistWithDistinguishedRelation : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I →
    IsOpenSubspace W (normalizedBlowup V I) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) →
      ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (_h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
        (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O)
        (J' : c'.S →+* MvPowerSeries (Fin c'.n) (WittVector p O))
        (E : Fin c.n → MvPowerSeries (Fin c'.n) (WittVector p O)),
        c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
        IsChartLift c' (AlgHom.id Λ K) P j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c'.C j' J' →
        (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
        (∀ i, J' (L.Φ (c.C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (c.C.coord i))) +
          algebraMap (WittVector p O) _ (j' (L.Φ (c.C.logFactor i))) * E i) →
        ∃ (ρ π₀ : O) (hh : MvPowerSeries (Fin c.n) (WittVector p O))
          (Θ : Fin c'.n → MvPowerSeries (Fin c.n) (WittVector p O)),
          (Vp.v ρ : ℝ) = r ∧ Vp.v π₀ < 1 ∧
          Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ hh)} = Ideal.span {j' (c'.C.definingEquation p)} ∧
          (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) ∧
          ∀ i, MvPowerSeries.subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) *
            MvPowerSeries.X i ∈ Ideal.span {rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ hh)}

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
