import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u

namespace Desingularization.LogResolution.JacobianResolution

abbrev PowerSeriesRing (κ : Type u) [Field κ] (m : ℕ) : Type u := MvPowerSeries (Fin m) κ

abbrev PolynomialRingOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : Type u := MvPolynomial (Fin N) (PowerSeriesRing κ m)

abbrev PolynomialRingOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : Type u := MvPolynomial (Fin N) (MvPolynomial (Fin m) κ)

noncomputable def mapCoeToPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : PolynomialRingOverPolynomial κ m N →+* PolynomialRingOverPowerSeries κ m N :=
  MvPolynomial.map (MvPolynomial.coeToMvPowerSeries.ringHom)

noncomputable def parameter (κ : Type u) [Field κ] {m : ℕ} (N : ℕ) (i : Fin m) : PolynomialRingOverPowerSeries κ m N := MvPolynomial.C (MvPowerSeries.X i)

def IntDerivation (R : Type u) [CommRing R] : Type u := {d : R →+ R // ∀ a b, d (a * b) = a * d b + b * d a}

variable {R : Type u} [CommRing R]

def IsRegularAwayFrom (π : R) : Prop := ∀ (q : Ideal R) [q.IsPrime], π ∉ q → IsRegularLocalRing (Localization.AtPrime q)

noncomputable def jacobianDet {l : ℕ} (D : Fin l → IntDerivation R) (F : Fin l → R) : R := (Matrix.of fun i j => (D j).1 (F i)).det

variable (p : ℕ) [Fact p.Prime]

def AmbientRingsRegularWithPBasis : Prop := ∀ (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite → ∀ m N : ℕ,
  IsNoetherianRing (PolynomialRingOverPowerSeries κ m N) ∧ IsRegularAwayFrom (1 : PolynomialRingOverPowerSeries κ m N) ∧ IsRegularAwayFrom (1 : PolynomialRingOverPolynomial κ m N) ∧
  ∃ (D : ℕ) (v : Fin D → PolynomialRingOverPolynomial κ m N), IsPBasis p v ∧ IsPBasis p (mapCoeToPowerSeries κ m N ∘ v)

def NewtonApproximation : Prop := ∀ (P E : Type u) [CommRing P] [CommRing E] [CharP P p] (D : ℕ) (v : Fin D → P), IsPBasis p v →
  ∀ (π : E), IsAdicComplete (Ideal.span {π}) E → ∀ (φ : P →+* E) (l : ℕ) (F : Fin l → P) (Dr : Fin l → IntDerivation P)
    (m n : ℕ), 2 * m < n → φ (jacobianDet Dr F) ∣ π ^ m → (∀ i, π ^ n ∣ φ (F i)) →
    ∃ ψ : P →+* E, (∀ i, ψ (F i) = 0) ∧ ∀ f, π ^ (n - m) ∣ ψ f - φ f

def CohenStructureTheoremCharP : Prop := ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
  IsAdicComplete (IsLocalRing.maximalIdeal A) A → (p : A) = 0 → ∀ [CharP (IsLocalRing.ResidueField A) p],
  (frobenius (IsLocalRing.ResidueField A) p).Finite →
  ∃ (m : ℕ) (φ : PowerSeriesRing (IsLocalRing.ResidueField A) m →+* A), Function.Surjective φ ∧
    ∀ i, φ (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal A

end Desingularization.LogResolution.JacobianResolution
