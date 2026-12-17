import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def ResolvesCompleteLocalRingCharZero : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (IsLocalRing.maximalIdeal A) A → CharZero (IsLocalRing.ResidueField A) → LocalResolutionProperty A

def HironakaSingleBlowupCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType f] [QuasiCompact f], IsReduced X → ResolvesByBlowup X

def IsNoetherianAndRegularPolynomialRings : Prop :=
  ∀ (κ : Type u) [Field κ] (m N : ℕ),
    IsNoetherianRing (MvPolynomialOverPowerSeries κ m N) ∧ IsRegularAwayFrom (1 : MvPolynomialOverPowerSeries κ m N) ∧ IsRegularAwayFrom (1 : MvPolynomialOverPolynomial κ m N)

def WeakJacobianOverPowerSeriesPolyCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ), WeakJacobianCondition (pderivOverPowerSeries κ m N)

def ElkikIdealNotLeOfRegularCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) (B : Type u) [CommRing B] (φ : MvPolynomialOverPowerSeries κ m N →+* B),
    Function.Surjective φ → ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) →
      ¬ elkikIdealPDeriv κ m N (RingHom.ker φ) ≤ Q.comap φ

def NewtonLemmaOverPolynomial : Prop :=
  ∀ (κ : Type u) [Field κ] (m N : ℕ) (E : Type u) [CommRing E] (π : E), IsAdicComplete (Ideal.span {π}) E →
    ∀ (φ : MvPolynomialOverPolynomial κ m N →+* E) (l : ℕ) (F : Fin l → MvPolynomialOverPolynomial κ m N) (s : Fin l → Fin m ⊕ Fin N) (a n : ℕ), 2 * a < n →
      φ (jacobianDet (pderivOverPolynomial κ m N ∘ s) F) ∣ π ^ a → (∀ i, π ^ n ∣ φ (F i)) →
      ∃ ψ : MvPolynomialOverPolynomial κ m N →+* E, (∀ i, ψ (F i) = 0) ∧ (∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)) ∧
        ∀ f, π ^ (n - a) ∣ ψ f - φ f

def AlgebraizationCompleteIntersectionCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N l : ℕ) (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N)
    (π : MvPolynomialOverPowerSeries κ m N) (M : ℕ),
    (∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
    π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F) →
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra κ D) (_ : Algebra.FiniteType κ D) (π₀ : D), IsRegularAwayFrom π₀ ∧
      ∃ e : AdicCompletion (Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range F)) π})
          (MvPolynomialOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) ≃+* AdicCompletion (Ideal.span {π₀}) D,
        Associated (e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) π))) (algebraMap D _ π₀)

def CohenStructureTheoremCharZero : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (IsLocalRing.maximalIdeal A) A → CharZero (IsLocalRing.ResidueField A) →
    ∃ (m : ℕ) (φ : FormalPowerSeriesRing (IsLocalRing.ResidueField A) m →+* A), Function.Surjective φ ∧
      ∀ i, φ (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal A

def FiniteTypeResolvesOfRegularAwayCharZero : Prop :=
  ∀ (κ D : Type u) [Field κ] [CharZero κ] [CommRing D] [Algebra κ D] [Algebra.FiniteType κ D] (π : D),
    IsRegularAwayFrom π → ResolvesBlowupsCenteredOnZeroLocus D π

def CompleteIntersectionResolvesCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N l : ℕ) (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N)
    (π : MvPolynomialOverPowerSeries κ m N) (M : ℕ),
    (∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
    π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F) →
    ResolvesBlowupsCenteredOnZeroLocus (MvPolynomialOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π)

def BlowupElkikIdealLocallyResolvableCharZero : Prop :=
  CompleteIntersectionResolvesCharZero.{u} → ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) (B : Type u) [CommRing B] (φ : MvPolynomialOverPowerSeries κ m N →+* B),
    Function.Surjective φ → ∀ (π : B) (M : ℕ) (j' : Ideal B),
    (∀ i, φ (tVarOverPowerSeries κ N i) ∈ Ideal.span {π}) → π ^ M ∈ (elkikIdealPDeriv κ m N (RingHom.ker φ)).map φ * j' →
    ∀ (Y₁ : Scheme.{u}) (b : Y₁ ⟶ Spec (CommRingCat.of B)),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf b (Desingularization.Blowup.specIdealSheaf ((elkikIdealPDeriv κ m N (RingHom.ker φ)).map φ * j')) →
      π ∈ nonZeroDivisors B → ∀ y : Y₁, b.base y ∈ zeroLocus π → IsLocallyResolvableAt Y₁ (b.base ⁻¹' zeroLocus π) y

def IsClosedSingularLocusOverPowerSeriesCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m : ℕ) (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of (FormalPowerSeriesRing κ m)))
    [LocallyOfFiniteType f], IsClosed (nonRegularLocus Y)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
