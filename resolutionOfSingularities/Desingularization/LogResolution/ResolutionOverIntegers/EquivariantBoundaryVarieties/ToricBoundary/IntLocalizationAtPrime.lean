import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

instance instIsPrimeSpanInt (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime := by
  have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact (Ideal.span_singleton_prime hne).2 (Nat.prime_iff_prime_int.1 hp.out)

abbrev intLocalizationAtPrime (p : ℕ) [Fact p.Prime] : Type := Localization.AtPrime (Ideal.span {(p : ℤ)})

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
