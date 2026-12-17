import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.AllRanks.Local.GradedData

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep

section defs

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]

def KummerRootData (y : Subalgebra k K) {r : ℕ} (m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L) (Ot : Subalgebra k L) :
    Prop :=
  IsLocalRing y ∧ IsNoetherianRing y ∧ IsIntegrallyClosed y ∧
  (∀ x : K, ∃ a ∈ y, ∃ b ∈ y, b ≠ 0 ∧ x = a / b) ∧ 0 < m ∧ (∀ i, G i ∈ y) ∧
  (∀ i, n i ^ m = algebraMap K L (G i)) ∧ IsPrimitiveRoot ζ m ∧
  IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ ∧
  (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0}

def PartOfRegularParametersAt {r : ℕ} (n : Fin r → L) (Ot : Subalgebra k L) (M : Ideal Ot) : Prop :=
  M.IsMaximal ∧ IsRegularLocalRing (localizationAt Ot M) ∧
  (∀ i, n i ∈ localizationAt Ot M ∧ IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i)) ∧
  (∀ c : Fin r → L, (∀ i, c i ∈ localizationAt Ot M) → (∑ i, c i * n i) ∈ maximalIdealSqSet (localizationAt Ot M) →
    ∀ i, IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (c i))

def InInertiaAt (Ot : Subalgebra k L) (M : Ideal Ot) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : Ot, ∃ h : σ (x : L) ∈ Ot, (⟨σ (x : L), h⟩ : Ot) - x ∈ M

noncomputable def kummerCharacter {r : ℕ} (n : Fin r → L) (σ : L ≃ₐ[K] L) (i : Fin r) : L := σ (n i) / n i

noncomputable def laurentMonomial {r : ℕ} (n : Fin r → L) (a : Fin r → ℤ) : L := ∏ i, n i ^ a i

def inertiaInvariantExponents {r : ℕ} (n : Fin r → L) (Ot : Subalgebra k L) (M : Ideal Ot) : Set (Fin r → ℤ) :=
  {a | ∀ σ : L ≃ₐ[K] L, InInertiaAt Ot M σ → ∏ i, kummerCharacter n σ i ^ a i = 1}

def IsInBaseField (x : L) : Prop := x ∈ Set.range (algebraMap K L)

noncomputable def baseRingInExtension [IsScalarTower k K L] (y : Subalgebra k K) : Subalgebra k L :=
  y.map (IsScalarTower.toAlgHom k K L)

def monomialCoefficients {r : ℕ} (n : Fin r → L) (Ot : Subalgebra k L) (M : Ideal Ot) (a : Fin r → ℤ) : Set K :=
  {f | algebraMap K L f / laurentMonomial n a ∈ localizationAt Ot M}

end defs

def KummerCharacterInjectiveOnInertia : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), KummerRootData y m G n ζ Ot → PartOfRegularParametersAt n Ot M →
    (∀ (σ : L ≃ₐ[K] L) (i : Fin r), kummerCharacter n σ i ^ m = 1 ∧ σ (n i) = kummerCharacter n σ i * n i) ∧
    (∀ σ τ : L ≃ₐ[K] L, InInertiaAt Ot M σ → InInertiaAt Ot M τ → ∀ i, kummerCharacter n (σ * τ) i = kummerCharacter n σ i * kummerCharacter n τ i) ∧
    (∀ σ : L ≃ₐ[K] L, InInertiaAt Ot M σ → (∀ i, kummerCharacter n σ i = 1) → σ = 1)

def KummerBranchPrimesDistinct : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), KummerRootData y m G n ζ Ot → PartOfRegularParametersAt n Ot M →
    ∃ pp : Fin r → Ideal y,
      (∀ i, (pp i).IsPrime) ∧
      (∀ i (g : y), g ∈ pp i ↔ ∃ c ∈ localizationAt Ot M, algebraMap K L (g : K) = n i * c) ∧
      (∀ i (g : y), (g : K) = G i → (Ideal.span {g}).radical = pp i) ∧
      (∀ i j, i ≠ j → pp i ≠ pp j)

def MonomialCoefficientsPrincipal : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), KummerRootData y m G n ζ Ot → PartOfRegularParametersAt n Ot M →
    ∀ a ∈ inertiaInvariantExponents (K := K) n Ot M, ∃ f : K, f ≠ 0 ∧
      algebraMap K L f / laurentMonomial n a ∈ localizationAt Ot M ∧ (algebraMap K L f / laurentMonomial n a)⁻¹ ∈ localizationAt Ot M ∧
      ∀ g : K, g ∈ monomialCoefficients n Ot M a ↔ ∃ h ∈ y, g = h * f

noncomputable def normalisationInKummerField {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (y : Subalgebra k K) {r : ℕ} (n : Fin r → L) : Subalgebra k L :=
  Curves.LocalToGlobal.kummerIntegralClosure K (baseRingInExtension y) n

def IsNormalisedKummerData {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    (y : Subalgebra k K) {r : ℕ} (m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L) (Ot : Subalgebra k L)
    (M : Ideal Ot) : Prop :=
  KummerRootData y m G n ζ Ot ∧ PartOfRegularParametersAt n Ot M ∧ ∀ a : Fin r → ℤ, IsInBaseField (K := K) (laurentMonomial n a) ↔ a ∈ inertiaInvariantExponents (K := K) n Ot M

def KummerRootsRenormalise : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), KummerRootData y m G n ζ Ot → PartOfRegularParametersAt n Ot M →
    ∃ υ : Fin r → K, (∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y) ∧
      ∀ (L' : Type u) [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] (n0 : Fin r → L') (ζ' : L')
        (Ot' : Subalgebra k L'), KummerRootData y m (fun i => υ i * G i) n0 ζ' Ot' →
      ∃ n' : Fin r → L', KummerRootData y m (fun i => υ i * G i) n' ζ' Ot' ∧
        (∀ a ∈ inertiaInvariantExponents (K := K) n Ot M, IsInBaseField (K := K) (laurentMonomial n' a)) ∧
        (∀ a : Fin r → ℤ, IsInBaseField (K := K) (laurentMonomial n' a) → a ∈ inertiaInvariantExponents (K := K) n Ot M) ∧
        ∀ M' : Ideal Ot', M'.IsMaximal →
          IsNormalisedKummerData y m (fun i => υ i * G i) n' ζ' Ot' M' ∧ inertiaInvariantExponents (K := K) n' Ot' M' = inertiaInvariantExponents (K := K) n Ot M

def KummerFieldMonomialDecomposition : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), IsNormalisedKummerData y m G n ζ Ot M →
    (∀ h ∈ IntermediateField.adjoin K (Set.range n), ∃ (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → K),
      h = ∑ a ∈ s, algebraMap K L (c a) * laurentMonomial n a) ∧
    ∀ (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → K),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a - b ∉ inertiaInvariantExponents (K := K) n Ot M) →
      ∑ a ∈ s, algebraMap K L (c a) * laurentMonomial n a = 0 → ∀ a ∈ s, c a = 0

def KummerNormalisationGraded : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), IsNormalisedKummerData y m G n ζ Ot M →
    (∀ h ∈ normalisationInKummerField y n, ∃ (s : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → L),
      (∀ a ∈ s, f a ∈ normalisationInKummerField y n ∧ ∃ c : K, f a = algebraMap K L c * laurentMonomial n a) ∧ h = ∑ a ∈ s, f a) ∧
    (∀ c : K, algebraMap K L c ∈ normalisationInKummerField y n ↔ c ∈ y) ∧
    ∀ (c : K) (a : Fin r → ℤ), algebraMap K L c * laurentMonomial n a ∈ normalisationInKummerField y n ↔ c ∈ monomialCoefficients n Ot M (-a)

def KummerNormalisationLocal : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), IsNormalisedKummerData y m G n ζ Ot M →
    IsLocalRing (normalisationInKummerField y n) ∧
    (∀ h ∈ normalisationInKummerField y n, ∃ g ∈ y, IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (h - algebraMap K L g)) ∧
    (∀ g ∈ y, IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (algebraMap K L g) ↔ IsNonunitIn (y : Set K) g) ∧
    ∀ (c : K) (a : Fin r → ℤ), a ∉ inertiaInvariantExponents (K := K) n Ot M → algebraMap K L c * laurentMonomial n a ∈ normalisationInKummerField y n →
      IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (algebraMap K L c * laurentMonomial n a)

def KummerNormalisationRegularEssEtale : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), IsNormalisedKummerData y m G n ζ Ot M →
    (∃ hle : normalisationInKummerField y n ≤ localizationAt Ot M,
      @Algebra.EssentiallyEtale (normalisationInKummerField y n) (localizationAt Ot M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra) ∧
    IsRegularLocalRing (normalisationInKummerField y n) ∧ ringKrullDim (normalisationInKummerField y n) = ringKrullDim y ∧
    (∀ i, n i ∈ normalisationInKummerField y n ∧ IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (n i)) ∧
    (∀ c : Fin r → L, (∀ i, c i ∈ normalisationInKummerField y n) → (∑ i, c i * n i) ∈ maximalIdealSqSet (normalisationInKummerField y n) →
      ∀ i, IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (c i))

def KummerNormalisationRegularParameters : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (y : Subalgebra k K) (r m : ℕ) (G : Fin r → K) (n : Fin r → L) (ζ : L)
    (Ot : Subalgebra k L) (M : Ideal Ot), IsNormalisedKummerData y m G n ζ Ot M →
    ∀ e : ℕ, ringKrullDim y = e → ∃ (hr : r ≤ e) (N : Fin e → L),
      (∀ i : Fin r, N (Fin.castLE hr i) = n i) ∧
      (∀ l, N l ∈ normalisationInKummerField y n ∧ ∃ (c : K) (a : Fin r → ℤ), N l = algebraMap K L c * laurentMonomial n a) ∧
      ∀ x : normalisationInKummerField y n, x ∈ Ideal.span {z : normalisationInKummerField y n | ∃ l, (z : L) = N l} ↔
        IsNonunitIn ((normalisationInKummerField y n : Subalgebra k L) : Set L) (x : L)

end Foliation.AllRanks.Local.GradedData
