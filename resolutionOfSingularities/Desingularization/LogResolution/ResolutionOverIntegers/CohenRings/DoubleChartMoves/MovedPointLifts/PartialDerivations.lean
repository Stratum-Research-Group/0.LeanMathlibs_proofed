import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Mathlib.RingTheory.Derivation.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

section
variable {p n : ℕ} {S : Type w} [CommRing S]

def IsPartialDerivations (C : StrictLogChart p n S) (D : Fin n → Derivation ℤ S S) : Prop :=
  ∀ l m, D l (C.coord m) = if l = m then 1 else 0

def ExistsUniquePartialDerivations (p n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ C : StrictLogChart p n S, (∃ D, IsPartialDerivations C D) ∧ ∀ D D', IsPartialDerivations C D → IsPartialDerivations C D' → D = D'

def FormalExpansionLinearCoeffEq (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (D : Fin n → Derivation ℤ S S), IsPartialDerivations C D →
    ∀ (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)), IsFormalExpansionMap C j J →
    ∀ s l, MvPowerSeries.coeff (Finsupp.single l 1) (J s) = j (D l s) * j (C.logFactor l)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
