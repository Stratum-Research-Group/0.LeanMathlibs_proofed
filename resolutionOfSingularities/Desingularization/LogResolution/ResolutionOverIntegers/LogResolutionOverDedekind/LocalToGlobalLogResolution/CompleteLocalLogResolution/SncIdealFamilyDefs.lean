import Desingularization.LogResolution.JacobianAlgebraization.JacobianCriterionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution

def IsSncIdealFamily (O : Type u) [CommRing O] [IsLocalRing O] (P : Ideal O) {ι : Type} (H : ι → Ideal O) : Prop :=
  IsRegularLocalRing O ∧ ∃ (n : ℕ) (z : Fin n → O) (b : Fin n → ℕ) (a : ι → Fin n → ℕ),
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z ∧ P = Ideal.span {∏ k, z k ^ b k} ∧
    (∀ j, H j = Ideal.span {∏ k, z k ^ a j k}) ∧ (∀ j k, b k = 0 → a j k ≤ 1) ∧
    (∀ j k k', b k = 0 → b k' = 0 → a j k ≠ 0 → a j k' ≠ 0 → k = k') ∧
    (∀ j j' k, b k = 0 → a j k ≠ 0 → a j' k ≠ 0 → j = j')

def IsInvertibleIdeal (O : Type u) [CommRing O] (I : Ideal O) : Prop := ∃ f ∈ nonZeroDivisors O, I = Ideal.span {f}

def IsSncAwayFrom {B : Type u} [CommRing B] (π : B) {ι : Type} (h : ι → B) : Prop :=
  ∀ (q : Ideal B) [q.IsPrime], π ∉ q →
    IsSncIdealFamily (Localization.AtPrime q) ⊤ (fun j => Ideal.span {algebraMap B (Localization.AtPrime q) (h j)})

def elkikIdeal {R : Type u} [CommRing R] (J : Ideal R) (x : Set R) : Ideal R :=
  Ideal.span {y | ∃ (l : ℕ) (F : Fin l → R) (D : Fin l → IntDerivation R) (h : R), (∀ i, F i ∈ J) ∧
    (∀ g ∈ J, h * g ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ c ∈ x, (D j).1 c = 0) ∧ y = h * jacobianDet D F}

def elkikIdealWithVars {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) {c : ℕ} (x : Fin c → R) (I : Finset (Fin c)) : Ideal B :=
  (elkikIdeal (RingHom.ker φ) (x '' (I : Set (Fin c)))).map φ ⊔ Ideal.span ((fun i => φ (x i)) '' (I : Set (Fin c)))

noncomputable def prodElkikIdealWithVars {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) {c : ℕ} (x : Fin c → R) : Ideal B :=
  ∏ I : Finset (Fin c), elkikIdealWithVars φ x I

def IsSncIdealFamilyLocalization : Prop :=
  ∀ (O O' : Type u) [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] [Algebra O O'] (q : Ideal O) [q.IsPrime]
    [IsLocalization.AtPrime O' q] (P : Ideal O) (ι : Type) (H : ι → Ideal O),
    IsSncIdealFamily O P H → IsSncIdealFamily O' (P.map (algebraMap O O')) (fun j => (H j).map (algebraMap O O'))

def IsSncIdealFamilyMapIffOfFlat : Prop :=
  ∀ (O O' : Type u) [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] [IsNoetherianRing O] [IsNoetherianRing O']
    (φ : O →+* O') [IsLocalHom φ], φ.Flat → ∀ π : O, π ∈ maximalIdeal O →
    (∀ (N : ℕ) (x : O'), ∃ a : O, x - φ a ∈ Ideal.span {φ π ^ N}) →
    ∀ (ι : Type) (H : ι → Ideal O),
      IsSncIdealFamily O (Ideal.span {π}) H ↔ IsSncIdealFamily O' (Ideal.span {φ π}) (fun j => (H j).map φ)

def IsInvertibleIdealMapIffOfFlat : Prop :=
  ∀ (O O' : Type u) [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] [IsNoetherianRing O] [IsNoetherianRing O']
    (φ : O →+* O') [IsLocalHom φ], φ.Flat → ∀ I : Ideal O, IsInvertibleIdeal O I ↔ IsInvertibleIdeal O' (I.map φ)

def IsSncIdealFamilyOfVerticalPrincipal : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] (P : Ideal O) (ι : Type) (H : ι → Ideal O) (I : Set ι),
    IsSncIdealFamily O P (fun i : I => H i) → (∀ i, i ∉ I → (H i).IsPrincipal ∧ ∃ c : ℕ, P ^ c ≤ H i) → IsSncIdealFamily O P H

def ElkikIdealWithVarsNotLeOfRegular (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R B : Type u) [CommRing R] [CommRing B] [IsNoetherianRing R] [CharP R p] (D : ℕ) (v : Fin D → R), IsPBasis p v →
    ∀ (φ : R →+* B), Function.Surjective φ → ∀ (c : ℕ) (x : Fin c → R) (Q : Ideal B) [Q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime (Q.comap φ)) →
    IsSncIdealFamily (Localization.AtPrime Q) ⊤ (fun j => Ideal.span {algebraMap B (Localization.AtPrime Q) (φ (x j))}) →
    ∀ I : Finset (Fin c), ¬ elkikIdealWithVars φ x I ≤ Q

def ExistsJacobianDvdOfSpanEq : Prop :=
  ∀ (R B B₁ : Type u) [CommRing R] [CommRing B] [CommRing B₁] (φ : R →+* B) (β : B →+* B₁) (c : ℕ) (x : Fin c → R)
    (j' : Ideal B) (g : B₁), g ∈ nonZeroDivisors B₁ → (prodElkikIdealWithVars φ x * j').map β = Ideal.span {g} →
    ∀ (Q : Ideal B₁) [Q.IsPrime], ∃ (I : Finset (Fin c)) (a : B₁), a ∉ Q ∧ (∀ i, i ∉ I → β (φ (x i)) ∣ g * a) ∧
      ∃ (l : ℕ) (F : Fin l → R) (D : Fin l → IntDerivation R) (h : R), (∀ i, F i ∈ RingHom.ker φ) ∧
        (∀ f ∈ RingHom.ker φ, h * f ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ i ∈ I, (D j).1 (x i) = 0) ∧
        β (φ (h * jacobianDet D F)) ∣ g * a

def ExistsNewtonLiftFixingVars (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R₀ E : Type u) [CommRing R₀] [CommRing E] (N : ℕ) [CharP (MvPolynomial (Fin N) R₀) p] (D : ℕ)
    (v : Fin D → MvPolynomial (Fin N) R₀), IsPBasis p v → ∀ (π : E), IsAdicComplete (Ideal.span {π}) E →
    ∀ (φ : MvPolynomial (Fin N) R₀ →+* E) (l : ℕ) (F : Fin l → MvPolynomial (Fin N) R₀)
      (Dr : Fin l → IntDerivation (MvPolynomial (Fin N) R₀)) (m n : ℕ), 2 * m < n → φ (jacobianDet Dr F) ∣ π ^ m → (∀ i, π ^ n ∣ φ (F i)) →
    ∀ S : Set (Fin N), (∀ j, ∀ k ∈ S, (Dr j).1 (MvPolynomial.X k) = 0) →
      ∃ ψ : MvPolynomial (Fin N) R₀ →+* E, (∀ i, ψ (F i) = 0) ∧ (∀ f, π ^ (n - m) ∣ ψ f - φ f) ∧
        ∀ k ∈ S, ψ (MvPolynomial.X k) = φ (MvPolynomial.X k)

def ExistsFiniteTypeModelOfAdicCompletion (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite → ∀ (m N l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N)
    (Dr : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (π : PolynomialRingOverPowerSeries κ m N) (M : ℕ) (ι : Type) (col : ι → Fin N), Function.Injective col →
  (∀ j i, (Dr j).1 (MvPolynomial.X (col i)) = 0) →
  (∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
  π ^ M ∈ Ideal.span {jacobianDet Dr F} ⊔ Ideal.span (Set.range F) →
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra κ D) (_ : Algebra.FiniteType κ D) (π₀ : D) (ξ : ι → D), IsSncAwayFrom π₀ ξ ∧
    ∃ e : AdicCompletion (Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range F)) π}) (PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) ≃+*
        AdicCompletion (Ideal.span {π₀}) D,
      Associated (e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) π))) (algebraMap D _ π₀) ∧
      ∀ i, e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X (col i)))) = algebraMap D _ (ξ i)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
