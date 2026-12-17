import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

variable (p : ℕ) [Fact p.Prime]

def IsAdmissibleFrame (flat : Bool) {K : Type u} [Field K] [Algebra (intLocalizationAtPrime.{u} p) K] (F : EquivariantBoundaryVariety (intLocalizationAtPrime.{u} p) K 0) : Prop :=
  F.p = p ∧ IsQuasiProjective F.X ∧ (flat = true → Function.Injective (algebraMap (intLocalizationAtPrime.{u} p) K)) ∧
    (flat = false → ((p : ℕ) : K) = 0)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
