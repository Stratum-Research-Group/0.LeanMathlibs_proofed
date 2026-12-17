import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

def IsJapanese (D : Type u) [CommRing D] [IsDomain D] : Prop :=
  ∀ (E : Type u) [CommRing E] [IsDomain E] [Algebra D E], Function.Injective (algebraMap D E) →
    Module.Finite D E → Module.Finite E (integralClosure E (FractionRing E))

def CompleteDomainFiniteOverNormal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (D : Type u) [CommRing D] [IsDomain D] [Algebra A D], Function.Surjective (algebraMap A D) →
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R) (_ : IsIntegrallyClosed R)
      (_ : Algebra R D), Function.Injective (algebraMap R D) ∧ Module.Finite R D ∧
      (CharZero R ∨ ∃ (_ : CharP R p), (frobenius R p).Finite)

def IsJapaneseOfFrobeniusFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [CharP R p], (frobenius R p).Finite → IsJapanese R

def NoetherNormalizationComplete : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], IsCohenRing p κ O →
    ∀ (m : ℕ) (D : Type u) [CommRing D] [IsDomain D] (φ : MvPowerSeries (Fin m) O →+* D),
      Function.Surjective φ →
      ((p : D) ≠ 0 → ∃ (n : ℕ) (g : MvPowerSeries (Fin n) O →+* D), Function.Injective g ∧ g.Finite) ∧
      ((p : D) = 0 → ∃ (n : ℕ) (g : MvPowerSeries (Fin n) (ResidueField O) →+* D),
        Function.Injective g ∧ g.Finite)

def MvPowerSeriesIntegrallyClosed : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsIntegrallyClosed O] (n : ℕ),
    IsIntegrallyClosed (MvPowerSeries (Fin n) O)

def MvPowerSeriesFrobeniusFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], IsFrobeniusFinite p κ →
    ∀ (n : ℕ) [CharP (MvPowerSeries (Fin n) κ) p], (frobenius (MvPowerSeries (Fin n) κ) p).Finite

def PowerSeriesIntegrallyClosed : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A],
    IsIntegrallyClosed (PowerSeries A)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
