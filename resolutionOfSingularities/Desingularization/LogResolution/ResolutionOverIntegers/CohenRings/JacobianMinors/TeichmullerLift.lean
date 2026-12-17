import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.MvPowerSeries.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section

variable {Λ : Type u} [CommRing Λ]

noncomputable def polynomialCoordinates {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (N : ℕ) : Fin (e + m + N) → MvPolynomial (Fin N) Λ :=
  Fin.append (fun j => C (Fin.append s t j)) (fun j => X j)

noncomputable def polynomialFrobeniusLift (p : ℕ) (φ : Λ →+* Λ) (N : ℕ) : MvPolynomial (Fin N) Λ →+* MvPolynomial (Fin N) Λ :=
  (MvPolynomial.expand p).toRingHom.comp (MvPolynomial.map φ)

end

def IsFrobeniusLift (p : ℕ) {S : Type*} [CommRing S] {d : ℕ} (x : Fin d → S) (Φ : S →+* S) : Prop :=
  (∀ i, Φ (x i) = x i ^ p) ∧ ∀ a, (p : S) ∣ Φ a - a ^ p

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsTiltOfCoordinates (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {S : Type*} [CommRing S] {d : ℕ} (x : Fin d → S)
    (y : S →+* UntiltRing V ξ) (b : Fin d → O) : Prop :=
  ∀ i, Ideal.Quotient.mk _ (WittVector.teichmuller p (b i)) = y (x i)

def IsTeichmullerLift (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {S : Type*} [CommRing S] {d : ℕ} (x : Fin d → S)
    (y : S →+* UntiltRing V ξ) (b : Fin d → O) (j : S →+* WittVector p O) : Prop :=
  (Ideal.Quotient.mk _).comp j = y ∧ ∀ i, j (x i) = WittVector.teichmuller p (b i)

noncomputable def teichmullerEvalHom {Λ : Type u} [CommRing Λ] {N : ℕ} (jΛ : Λ →+* WittVector p O) (b : Fin N → O) :
    MvPolynomial (Fin N) Λ →+* WittVector p O :=
  MvPolynomial.eval₂Hom jΛ (fun i => WittVector.teichmuller p (b i))

abbrev WittPowerSeries (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] (d : ℕ) : Type u :=
  MvPowerSeries (Fin d) (WittVector p O)

def IsPolydiscMap {S : Type*} [CommRing S] {d : ℕ} (x : Fin d → S) (j : S →+* WittVector p O)
    (J : S →+* WittPowerSeries p O d) : Prop :=
  (∀ a, MvPowerSeries.constantCoeff (J a) = j a) ∧ ∀ i, J (x i) = MvPowerSeries.C (j (x i)) + MvPowerSeries.X i

noncomputable def quotientDerivativeVector (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {Λ : Type u} [CommRing Λ] {n N : ℕ}
    (j : MvPolynomial (Fin N) Λ →+* WittVector p O) (D : Fin n → Derivation ℤ Λ Λ) (F : MvPolynomial (Fin N) Λ)
    (q : WittVector p O) : Fin (n + N + 1) → UntiltRing V ξ :=
  Fin.cons (Ideal.Quotient.mk _ q) (fun i => Ideal.Quotient.mk _ (j (derivativeRow D F i)))

end

section
variable (p : ℕ) [Fact p.Prime]

def ExistsUniqueTeichmullerLift : Prop :=
  ∀ (S : Type u) [CommRing S] (d : ℕ) (x : Fin d → S), IsPBasisPair p x →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (ξ : WittVector p O), IsDistinguished V ξ →
  ∀ (y : S →+* UntiltRing V ξ) (b : Fin d → O), IsTiltOfCoordinates V ξ x y b → ∃! j, IsTeichmullerLift V ξ x y b j

def TeichmullerLiftCommFrobenius : Prop :=
  ∀ (S : Type u) [CommRing S] (d : ℕ) (x : Fin d → S), IsPBasisPair p x → ∀ Φ : S →+* S, IsFrobeniusLift p x Φ →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (b : Fin d → O) (j : S →+* WittVector p O),
    (∀ i, j (x i) = WittVector.teichmuller p (b i)) → (WittVector.frobenius : WittVector p O →+* _).comp j = j.comp Φ

def ExistsUniquePolydiscMap : Prop :=
  ∀ (S : Type u) [CommRing S] (d : ℕ) (x : Fin d → S), IsPBasisPair p x →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (j : S →+* WittVector p O),
    ∃! J, IsPolydiscMap x j J

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ}
  (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsUniqueTeichmullerLiftBase : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (ξ : WittVector p O), IsDistinguished V ξ → ∀ (y : Λ →+* UntiltRing V ξ) (b : Fin (e + m) → O),
    IsTiltOfCoordinates V ξ (Fin.append s t) y b → ∃! j, IsTeichmullerLift V ξ (Fin.append s t) y b j

def TeichmullerLiftCommFrobeniusPolynomial : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (jΛ : Λ →+* WittVector p O)
    (bst : Fin (e + m) → O), (∀ i, jΛ (Fin.append s t i) = WittVector.teichmuller p (bst i)) →
    (WittVector.frobenius : WittVector p O →+* _).comp jΛ = jΛ.comp φ ∧
    ∀ (N : ℕ) (b : Fin N → O), (WittVector.frobenius : WittVector p O →+* _).comp (teichmullerEvalHom jΛ b) =
      (teichmullerEvalHom jΛ b).comp (polynomialFrobeniusLift p φ N)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
