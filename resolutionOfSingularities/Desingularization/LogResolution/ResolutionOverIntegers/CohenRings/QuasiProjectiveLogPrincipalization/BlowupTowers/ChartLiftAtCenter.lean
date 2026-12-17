import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
variable {K : Type u} [Field K] [Algebra Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsChartLiftAtCenter (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → Function.Injective (algebraMap Λ K) → F.p = p → BoundaryContainsParameters F t →
    MonicPolynomialsHaveRoots Vp → ∀ W W₀ : PointSpace Λ K, IsOpenSubspace W W₀ → (∀ R ∈ W, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ R ∈ W, IsCenter P R →
        ∃ (c : ZariskiChart p (frameBoundaryIdeal F) W) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O), R ∈ spec c.A ∧
          IsChartLift c (AlgHom.id Λ K) P jj τ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
