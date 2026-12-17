import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ}
  (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def JacobianNormIndependentOfCharts : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W,
    ∀ (c₁ : ZariskiChart p (frameBoundaryIdeal F) V) (c₁' : ZariskiChart p (frameBoundaryIdeal F) W) (h₁ : c₁.n = c₁'.n) (L₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₁.C c₁'.C)
      (D₁ : c₁'.S) (j₁ : c₁'.S →+* WittVector p O) (τ₁ : Fin c₁'.n → O)
      (c₂ : ZariskiChart p (frameBoundaryIdeal F) V) (c₂' : ZariskiChart p (frameBoundaryIdeal F) W) (h₂ : c₂.n = c₂'.n) (L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₂.C c₂'.C)
      (D₂ : c₂'.S) (j₂ : c₂'.S →+* WittVector p O) (τ₂ : Fin c₂'.n → O),
      c₁.A ≤ c₁'.A → (∀ (a : K) (ha : a ∈ c₁.A) (ha' : a ∈ c₁'.A) (s : c₁.S), Ideal.Quotient.mk _ s = c₁.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L₁.Φ s) = c₁'.fch.ι ⟨a, ha'⟩) → IsJacobianElement Vp c₁ c₁' h₁ L₁ D₁ →
      IsChartLift c₁' (AlgHom.id Λ K) P j₁ τ₁ →
      c₂.A ≤ c₂'.A → (∀ (a : K) (ha : a ∈ c₂.A) (ha' : a ∈ c₂'.A) (s : c₂.S), Ideal.Quotient.mk _ s = c₂.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L₂.Φ s) = c₂'.fch.ι ⟨a, ha'⟩) → IsJacobianElement Vp c₂ c₂' h₂ L₂ D₂ →
      IsChartLift c₂' (AlgHom.id Λ K) P j₂ τ₂ →
      (untiltNorm Vp (j₁ (c₁'.C.definingEquation p)) (j₁ D₁) : ℝ) = untiltNorm Vp (j₂ (c₂'.C.definingEquation p)) (j₂ D₂)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
