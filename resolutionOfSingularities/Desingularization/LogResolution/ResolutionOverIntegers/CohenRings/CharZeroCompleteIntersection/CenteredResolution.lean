import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

abbrev FormalPowerSeriesRing (κ : Type u) [Field κ] (m : ℕ) : Type u := MvPowerSeries (Fin m) κ

abbrev MvPolynomialOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : Type u := MvPolynomial (Fin N) (FormalPowerSeriesRing κ m)

abbrev MvPolynomialOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : Type u := MvPolynomial (Fin N) (MvPolynomial (Fin m) κ)

noncomputable def mapToPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : MvPolynomialOverPolynomial κ m N →+* MvPolynomialOverPowerSeries κ m N :=
  MvPolynomial.map (MvPolynomial.coeToMvPowerSeries.ringHom)

noncomputable def tVarOverPowerSeries (κ : Type u) [Field κ] {m : ℕ} (N : ℕ) (i : Fin m) : MvPolynomialOverPowerSeries κ m N := MvPolynomial.C (MvPowerSeries.X i)

def IntDerivation (R : Type u) [CommRing R] : Type u := {d : R →+ R // ∀ a b, d (a * b) = a * d b + b * d a}

section
variable {R : Type u} [CommRing R]

def IsRegularAwayFrom (π : R) : Prop := ∀ (q : Ideal R) [q.IsPrime], π ∉ q → IsRegularLocalRing (Localization.AtPrime q)

noncomputable def jacobianDet {l : ℕ} (D : Fin l → IntDerivation R) (F : Fin l → R) : R := (Matrix.of fun i j => (D j).1 (F i)).det

def elkikIdeal (J : Ideal R) : Ideal R := Ideal.span {x | ∃ (l : ℕ) (F : Fin l → R) (D : Fin l → IntDerivation R) (h : R),
  (∀ i, F i ∈ J) ∧ (∀ g ∈ J, h * g ∈ Ideal.span (Set.range F)) ∧ x = h * jacobianDet D F}

end

def JacobianCriterionRegular : Prop := ∀ (R B : Type u) [CommRing R] [CommRing B] [IsNoetherianRing R] (φ : R →+* B), Function.Surjective φ →
  ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime (Q.comap φ)) → ¬ elkikIdeal (RingHom.ker φ) ≤ Q.comap φ →
    IsRegularLocalRing (Localization.AtPrime Q)

def zeroLocus {B : Type u} [CommRing B] (π : B) : Set (Spec (CommRingCat.of B)) := {x | π ∈ PrimeSpectrum.asIdeal x}

def ResolvesBlowupsOverZeroLocus (B : Type u) [CommRing B] (π : B) : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of B)) (J : (Spec (CommRingCat.of B)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → (J.support : Set _) ⊆ zeroLocus π →
    ∃ (a : S'.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ S'), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧
      (a.support : Set S') ⊆ nonRegularLocus S' ∩ b.base ⁻¹' zeroLocus π ∧
      ∀ w : W, b.base (ρ.base w) ∈ zeroLocus π → IsRegularLocalRing (W.presheaf.stalk w)

def ResolvesBlowupsCenteredOnZeroLocus (B : Type u) [CommRing B] (π : B) : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of B)) (J : (Spec (CommRingCat.of B)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → (J.support : Set _) = zeroLocus π →
    ∃ (a : S'.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ S'), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧
      (a.support : Set S') ⊆ nonRegularLocus S' ∩ b.base ⁻¹' zeroLocus π ∧
      ∀ w : W, b.base (ρ.base w) ∈ zeroLocus π → IsRegularLocalRing (W.presheaf.stalk w)

def ResolvesOverZeroLocusOfCentered : Prop := ∀ (B : Type u) [CommRing B] [IsNoetherianRing B] (π : B), π ∈ nonZeroDivisors B → ResolvesBlowupsCenteredOnZeroLocus B π → ResolvesBlowupsOverZeroLocus B π

def CenteredResolutionIffQuotientPowTorsion : Prop := ∀ (R R' : Type u) [CommRing R] [CommRing R'] [IsNoetherianRing R] (φ : R →+* R') (π : R) (N : ℕ),
  Function.Surjective φ → (∀ x, φ x = 0 → π ^ N * x = 0) → (ResolvesBlowupsCenteredOnZeroLocus R π ↔ ResolvesBlowupsCenteredOnZeroLocus R' (φ π))

def CenteredResolutionIffAdicCompletion : Prop := ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (π : R),
  ResolvesBlowupsCenteredOnZeroLocus R π ↔ ResolvesBlowupsCenteredOnZeroLocus (AdicCompletion (Ideal.span {π}) R) (algebraMap R _ π)

def CenteredResolutionOfRingEquivAssociated : Prop := ∀ (R R' : Type u) [CommRing R] [CommRing R'] (e : R ≃+* R') (π : R) (π' : R'),
  Associated (e π) π' → ResolvesBlowupsCenteredOnZeroLocus R π → ResolvesBlowupsCenteredOnZeroLocus R' π'

def IsLocallyResolvableAt (Y : Scheme.{u}) (Z : Set Y) (y : Y) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (j : Spec (CommRingCat.of B) ⟶ Y) (_ : IsOpenImmersion j) (π : B),
    y ∈ Set.range j.base ∧ j.base ⁻¹' Z = zeroLocus π ∧ ResolvesBlowupsOverZeroLocus B π

def ExistsBlowupRegularOfLocallyResolvable : Prop := ∀ (Y : Scheme.{u}) [IsNoetherian Y] (Z : Set Y), IsClosed Z → nonRegularLocus Y ⊆ Z → (∀ y ∈ Z, IsLocallyResolvableAt Y Z y) →
  (∀ (Y' : Scheme.{u}) (f : Y' ⟶ Y) (J : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf f J → IsClosed (nonRegularLocus Y')) →
  ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ Z ∧ IsRegularScheme W

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
