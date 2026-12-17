import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def GaussNormEqSupOnOpenPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (l : ℕ)
    (F : (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 →
    IsLUB ((fun q : (Fin n → O) × (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
        × (Fin l → Oˣ) =>
        untiltNorm V (q.2.1 (distinguishedPowerSeries π₀ h))
          (F.sum fun J g => q.2.1 g * ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) :
            (WittVector p O)ˣ) : WittVector p O))) ''
        {q | IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 < V.v ρ ∧ ∀ i, V.v ((q.2.2 i : O) - 1) < 1})
      (F.support.sup fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (F J)))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
