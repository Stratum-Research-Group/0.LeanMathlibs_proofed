import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

def ExistsPBasisOfFiniteExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ L : Type u) [Field κ] [CharP κ p] [Field L] [CharP L p] [Algebra κ L]
    [FiniteDimensional κ L] {ee : ℕ} (b : Fin ee → κ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b →
    ∃ b' : Fin ee → L, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b'

def FlatLocusIsOpen : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [Algebra A B] [Algebra.FiniteType A B]
    (z : Ideal B) [z.IsPrime], Module.Flat A (Localization.AtPrime z) →
    ∃ h : B, h ∉ z ∧ Module.Flat A (Localization.Away h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
