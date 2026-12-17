import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing

universe u

section
variable {Λ : Type u} [CommRing Λ]

noncomputable def coeffDerivative {σ : Type*} (D : Derivation ℤ Λ Λ) (g : MvPolynomial σ Λ) : MvPolynomial σ Λ :=
  ∑ n ∈ g.support, monomial n (D (coeff n g))

def IsDualToCoordinates {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ) : Prop :=
  ∀ i j, D i (Fin.append s t j) = if i = j then 1 else 0

noncomputable def derivativeRow {n N : ℕ} (D : Fin n → Derivation ℤ Λ Λ) (g : MvPolynomial (Fin N) Λ) :
    Fin (n + N) → MvPolynomial (Fin N) Λ :=
  Fin.append (fun i => coeffDerivative (D i) g) (fun j => pderiv j g)

noncomputable def frobeniusDerivativeMinor (p : ℕ) {n N c : ℕ} (D : Fin n → Derivation ℤ Λ Λ) (G dF : Fin c → MvPolynomial (Fin N) Λ)
    (sel : Fin c → Fin (n + N + 1)) : MvPolynomial (Fin N) Λ :=
  Matrix.det (Matrix.of fun a k =>
    Fin.cases (motive := fun _ => MvPolynomial (Fin N) Λ) (dF k) (fun i => derivativeRow D (G k) i ^ p) (sel a))

noncomputable def jacobianMinor {n N c : ℕ} (D : Fin n → Derivation ℤ Λ Λ) (G : Fin c → MvPolynomial (Fin N) Λ)
    (sel : Fin c → Fin (n + N)) : MvPolynomial (Fin N) Λ :=
  Matrix.det (Matrix.of fun a k => derivativeRow D (G k) (sel a))

def IsIndependentAt {N c : ℕ} (Q : Ideal (MvPolynomial (Fin N) Λ)) (G : Fin c → MvPolynomial (Fin N) Λ) : Prop :=
  ∀ (l : Fin c → MvPolynomial (Fin N) Λ) (h : MvPolynomial (Fin N) Λ), h ∉ Q → h * ∑ k, l k * G k ∈ Q ^ 2 → ∀ k, l k ∈ Q

def IsClosedPointInvertP (p : ℕ) {N : ℕ} (Q : Ideal (MvPolynomial (Fin N) Λ)) : Prop :=
  Q.IsPrime ∧ (p : MvPolynomial (Fin N) Λ) ∉ Q ∧
    ∀ Q' : Ideal (MvPolynomial (Fin N) Λ), Q'.IsPrime → Q ≤ Q' → (p : MvPolynomial (Fin N) Λ) ∉ Q' → Q' = Q

abbrev PolynomialModP (Λ : Type u) [CommRing Λ] (p N : ℕ) : Type u :=
  MvPolynomial (Fin N) Λ ⧸ Ideal.span {(p : MvPolynomial (Fin N) Λ)}

noncomputable def coordinatesModP (p : ℕ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (N : ℕ) : Fin (e + m + N) → PolynomialModP Λ p N :=
  fun i => Ideal.Quotient.mk _ (Fin.append (fun j => C (Fin.append s t j)) (fun j => X j) i)

end

section
variable (p : ℕ) [Fact p.Prime]

def FieldFormallySmoothOverZMod : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (ZMod p) K], Algebra.FormallySmooth (ZMod p) K

def KerCotangentToTensorInjective : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra (ZMod p) A],
    Function.Injective (KaehlerDifferential.kerCotangentToTensor (ZMod p) A (ResidueField A))

def BaseModPHasPBasis : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
      IsPBasisOfRing p (fun i => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (Fin.append s t i))

def MemSqSupSpanPOfDerivativesMem : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), Q.IsPrime → (p : MvPolynomial (Fin N) Λ) ∈ Q →
    ∀ f ∈ Q, (∀ i, derivativeRow D f i ∈ Q) → ∃ h ∉ Q, ∃ r, h * f - r * (p : MvPolynomial (Fin N) Λ) ∈ Q ^ 2

def ExistsFrobeniusMinorNotMemOfPMem : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N c : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), Q.IsPrime → (p : MvPolynomial (Fin N) Λ) ∈ Q →
    ∀ G : Fin c → MvPolynomial (Fin N) Λ, (∀ k, G k ∈ Q) → IsIndependentAt Q G →
    ∀ dF : Fin c → MvPolynomial (Fin N) Λ,
      (∀ k, (p : MvPolynomial (Fin N) Λ) * dF k = MvPolynomial.expand p (MvPolynomial.map φ (G k)) - G k ^ p) →
      ∃ sel : Fin c → Fin (e + m + N + 1), frobeniusDerivativeMinor p D G dF sel ∉ Q

def InvertPJacobsonAndDimLeOne : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ N : ℕ,
    (∀ P : Ideal (MvPolynomial (Fin N) Λ), P.IsPrime → (p : MvPolynomial (Fin N) Λ) ∉ P →
      P = sInf {Q | P ≤ Q ∧ IsClosedPointInvertP p Q}) ∧
    (∀ Q : Ideal (MvPolynomial (Fin N) Λ), IsClosedPointInvertP p Q →
      ringKrullDim (Λ ⧸ Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)) ≤ 1)

def MemSqOfDerivativesMemAtClosedPoint : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), IsClosedPointInvertP p Q →
    ∀ f ∈ Q, (∀ j, derivativeRow (fun i : Fin m => D (Fin.natAdd e i)) f j ∈ Q) → ∃ h ∉ Q, h * f ∈ Q ^ 2

def IndependentAtClosedPointOfIndependent : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
    ∀ (N c : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), Q.IsPrime → (p : MvPolynomial (Fin N) Λ) ∉ Q →
    ∀ G : Fin c → MvPolynomial (Fin N) Λ, (∀ k, G k ∈ Q) → IsIndependentAt Q G →
      ∃ Q', Q ≤ Q' ∧ IsClosedPointInvertP p Q' ∧ IsIndependentAt Q' G

def ExistsJacobianMinorNotMemOfPNotMem : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N c : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), Q.IsPrime → (p : MvPolynomial (Fin N) Λ) ∉ Q →
    ∀ G : Fin c → MvPolynomial (Fin N) Λ, (∀ k, G k ∈ Q) → IsIndependentAt Q G →
      ∃ sel : Fin c → Fin (m + N), jacobianMinor (fun i : Fin m => D (Fin.natAdd e i)) G sel ∉ Q

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
