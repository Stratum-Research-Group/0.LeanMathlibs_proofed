import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def SchwarzLemmaOnChart : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (π : IdealSheaf Λ K) (U : PointSpace Λ K) (fI : IdealSheaf Λ K)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O)
    (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (f : c.S) (a : c.A) (q : WittVector p O) (γ : ℝ),
    IsAdmissibleUntiltField Λ κ V → IsNormalVariety U →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J →
    c.fch.ι a = Ideal.Quotient.mk _ f → (∀ R ∈ spec c.A, fI R = spanIn R {((a : c.A) : K)}) →
    j f = q * j (c.C.definingEquation p) →
    γ ≤ (linearPartNorm V (j (c.C.definingEquation p)) (J f - algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O)) q * J (c.C.definingEquation p)) : ℝ) →
    BallGrowthGe π U fI P γ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
