import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def RingHomEqOfEqOnCoordsModAugmentation (V : PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] : Prop :=
  ∀ (C' : StrictLogChart p n' S') (π₀ : O) (ρ : Fin n → O) (h : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 →
    ∀ f g : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}),
      (∀ i, f (C'.coord i) = g (C'.coord i)) →
      (∀ s, f s - g s ∈ Ideal.map (Ideal.Quotient.mk _) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal (Fin n) (WittVector p O))) → f = g

def LocalizationIsRegular (p : ℕ) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (_C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime], IsRegularLocalRing (Localization.AtPrime z)

def CotangentLinearIndependentOfCoordsMem (p : ℕ) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] {k : ℕ} (e : Fin k → Fin n), Function.Injective e →
    (p : S) ∈ z → (∀ j, C.coord (e j) ∈ z) →
    ∃ hy : ∀ j, algebraMap S (Localization.AtPrime z) ((Fin.cases (p : S) (fun j => C.coord (e j)) :
        Fin (k + 1) → S) j) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime z),
      LinearIndependent (IsLocalRing.ResidueField (Localization.AtPrime z))
        (fun j => (IsLocalRing.maximalIdeal (Localization.AtPrime z)).toCotangent ⟨_, hy j⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
