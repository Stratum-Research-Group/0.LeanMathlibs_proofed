import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution

namespace Foliation.Curves.GaloisCharts

universe u

def AdjoinRootOfUnitStandardEtale : Prop :=
  ∀ (R S : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S],
    Function.Injective (algebraMap R S) →
    ∀ (m : ℕ), IsUnit (m : R) → ∀ (u : R), IsUnit u → ∀ x : S, x ^ m = algebraMap R S u →
      Algebra.IsStandardEtale R (Algebra.adjoin R ({x} : Set S))

def AdjoinRootAndUnityEtaleIntegralClosure : Prop :=
  ∀ (R L : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L],
    Function.Injective (algebraMap R L) →
    ∀ (m : ℕ), IsUnit (m : R) → ∀ (G : R), IsUnit G → ∀ g ζ : L, g ^ m = algebraMap R L G → ζ ^ m = 1 →
      (∀ x : L, ∃ a ∈ Algebra.adjoin R ({g, ζ} : Set L), ∃ b ∈ Algebra.adjoin R ({g, ζ} : Set L),
        b ≠ 0 ∧ x = a / b) →
      Algebra.Etale R (integralClosure R L)

end Foliation.Curves.GaloisCharts
