import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Mathlib.RingTheory.Derivation.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

def IsPartialDerivatives {n : ℕ} {S : Type w} [CommRing S] (C : LogChart n S)
    (D : Fin n → Derivation ℤ S S) : Prop :=
  ∀ l m, D l (C.coord m) = if l = m then 1 else 0

def PowerSeriesExtensionLinearCoeffEq (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : LogChart n S) (D : Fin n → Derivation ℤ S S), IsPartialDerivatives C D →
    ∀ (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)), IsPowerSeriesExtension C j J →
    ∀ s l, MvPowerSeries.coeff (Finsupp.single l 1) (J s) = j (D l s) * j (C.logCoordOrOne l)

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
