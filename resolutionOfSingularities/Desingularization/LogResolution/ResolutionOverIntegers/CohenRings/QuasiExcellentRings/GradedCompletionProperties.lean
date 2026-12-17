import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedIntegralClosureProperty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NagataRingProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev GradedCompletion (A : Type u) [CommRing A] (N : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Type u :=
  MvPowerSeries (Fin N) A ⧸
    I.map (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A)

def MvPowerSeriesIsAdicComplete : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], IsAdicComplete (maximalIdeal A) A →
    ∀ N : ℕ, IsAdicComplete (maximalIdeal (MvPowerSeries (Fin N) A)) (MvPowerSeries (Fin N) A)

def GradedCompletionIsDomain : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (N : ℕ) (I : Ideal (MvPolynomial (Fin N) A)),
    I.IsPrime → I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A) → IsDomain (GradedCompletion A N I)

def IntegralClosureFiniteOfGradedCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (N : ℕ) (S : Type u) [CommRing S] [IsDomain S]
    [Algebra A S] (φ : MvPolynomial (Fin N) A →ₐ[A] S), Function.Surjective φ →
    (RingHom.ker φ.toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A) →
    ∀ [IsDomain (GradedCompletion A N (RingHom.ker φ.toRingHom))],
    Module.Finite (GradedCompletion A N (RingHom.ker φ.toRingHom))
      (integralClosure (GradedCompletion A N (RingHom.ker φ.toRingHom))
        (FractionRing (GradedCompletion A N (RingHom.ker φ.toRingHom)))) →
    Module.Finite S (integralClosure S (FractionRing S))

def IntegralClosureSpannedByHomogeneousFractions : Prop :=
  ∀ (A : Type u) [CommRing A] (N : ℕ) (S : Type u) [CommRing S] [IsDomain S] [Algebra A S]
    (φ : MvPolynomial (Fin N) A →ₐ[A] S), Function.Surjective φ →
    (RingHom.ker φ.toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A) →
    ∀ x ∈ integralClosure S (FractionRing S),
      x ∈ Submodule.span S {y : FractionRing S | IsIntegral S y ∧
        ∃ (m n : ℕ) (p q : MvPolynomial (Fin N) A), p.IsHomogeneous m ∧ q.IsHomogeneous n ∧ φ q ≠ 0 ∧
          y * algebraMap S (FractionRing S) (φ q) = algebraMap S (FractionRing S) (φ p)}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
