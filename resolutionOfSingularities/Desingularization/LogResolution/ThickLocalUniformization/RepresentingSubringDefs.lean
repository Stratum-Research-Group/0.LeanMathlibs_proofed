import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions IsLocalRing

def Represents {A F : Type u} [CommRing A] [NormedField F] (I : Ideal A) (f : (A →+* F) → F) (â : AdicCompletion I A) : Prop :=
  ∀ π, IsAdmissible I π → ∀ π', IsCompletionExtension I π π' → f π = π' â

def ExistsNoetherianRepresentingSubring : Prop :=
  ∀ (κ R F : Type u) [Field κ] [CommRing R] [Algebra κ R] [IsNoetherianRing R] [IsLocalRing R]
    [Algebra.EssFiniteType κ R] [NormedField F] [IsUltrametricDist F] [CompleteSpace F],
    ExistsUniqueSolution κ (maximalIdeal R) (F := F) → ClosedUnderRingOperations κ (maximalIdeal R) (F := F) →
    ∀ (n : ℕ) (f : Fin n → (R →+* F) → F), (∀ i, IsHenselFunction κ (maximalIdeal R) (f i)) →
    ∃ (B : Subring (AdicCompletion (maximalIdeal R) R)) (hB : ∀ r : R, algebraMap R _ r ∈ B),
      IsNoetherianRing B ∧ IsLocalRing B ∧
      (∀ b : B, IsUnit (b : AdicCompletion (maximalIdeal R) R) → IsUnit b) ∧
      (∀ i, ∃ b ∈ B, Represents (maximalIdeal R) (f i) b) ∧
      (∀ b ∈ B, ∃ g : (R →+* F) → F, IsHenselFunction κ (maximalIdeal R) g ∧ Represents (maximalIdeal R) g b) ∧
      (∀ b c : B, (b : AdicCompletion (maximalIdeal R) R) ∣ c → b ∣ c) ∧
      ∀ (k : ℕ) (b : B), ∃ r : R,
        b - (algebraMap R _).codRestrict B hB r ∈ ((maximalIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ k

end Desingularization.LogResolution.ThickLocalUniformization
