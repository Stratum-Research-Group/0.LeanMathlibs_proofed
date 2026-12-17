import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe w

open IsLocalRing

variable {n : ℕ} {S : Type w} [CommRing S]

theorem isRegularLocalRing_localization {p : ℕ} (hR : LocalizationIsRegular p n S) (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime z) := hR C z

theorem linearIndependent_toCotangent_natCast_coord (p : ℕ) [Fact p.Prime] (hI : CotangentLinearIndependentOfCoordsMem p n S) (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] {k : ℕ}
    (e : Fin k → Fin n) (he : Function.Injective e) (hp : (p : S) ∈ z) (ht : ∀ j, C.coord (e j) ∈ z) :
    ∃ hy : ∀ j, algebraMap S (Localization.AtPrime z) ((Fin.cases (p : S) (fun j => C.coord (e j)) :
        Fin (k + 1) → S) j) ∈ maximalIdeal (Localization.AtPrime z),
      LinearIndependent (ResidueField (Localization.AtPrime z))
        (fun j => (maximalIdeal (Localization.AtPrime z)).toCotangent ⟨_, hy j⟩) :=
  hI C z e he hp ht

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates
