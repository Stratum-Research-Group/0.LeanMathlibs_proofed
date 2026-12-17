import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletionTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def NormBoundOnPolydiscOfMemSpan (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (f₀ : S) (γ : Fin n → ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
  ∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), IsLift V C j'' τ'' → IsDistinguished V (j'' (C.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j''
      (fun i => if i ∈ I then (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
    ∀ (e : S) (M N : ℕ), L.Φ e ∈ Ideal.span ({C'.definingEquation p, L.Φ f₀ ^ M * C'.monomial ^ N} : Set S') →
      untiltNorm V (j'' (C.definingEquation p)) (j'' e) ≤
        untiltNorm V (j'' (C.definingEquation p)) (j'' f₀) ^ M * untiltNorm V (j'' (C.definingEquation p)) (j'' C.monomial) ^ N

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
