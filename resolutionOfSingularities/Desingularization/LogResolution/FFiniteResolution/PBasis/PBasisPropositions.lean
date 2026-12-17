import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

def IsPBasisFractionRing : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R),
    IsPBasis p t → IsPBasis p (algebraMap R (FractionRing R) ∘ t)

def HasUniquePDegreeOfFrobeniusFinite : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFrobeniusFinite p k →
    (∃ e : ℕ, HasPDegree p k e) ∧ ∀ e e' : ℕ, HasPDegree p k e → HasPDegree p k e' → e = e'

def FrobeniusFiniteOfHasPDegree : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (e : ℕ), HasPDegree p k e → IsFrobeniusFinite p k

def PDegreeAddTrdeg : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharP k p] [CharP L p] [Algebra k L] [Algebra.EssFiniteType k L] (e d : ℕ),
    HasPDegree p k e → Algebra.trdeg k L = d → HasPDegree p L (e + d)

def HasPDegreeOfUniqueComponents : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [CharP Ω p] [Algebra k Ω] (K : IntermediateField k Ω)
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω), (∀ j, t j ∈ K) →
    (∀ f ∈ K, ∃! a : (ι → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p t I * a I ^ p) →
    HasPDegree p K (Fintype.card ι)

def IsPBasisRegularParamsAppendResidueLift : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] (_ : IsRegularLocalRing R), IsFrobeniusFinite p R →
    ∀ (d m : ℕ) (u : Fin d → R) (W : Fin m → R), Ideal.span (Set.range u) = maximalIdeal R →
      ringKrullDim R = d → IsPBasis p (residue R ∘ W) → IsPBasis p (Fin.append u W)

def PDegreeFractionRingRegularLocal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [CharP R p] (_ : IsRegularLocalRing R), IsFrobeniusFinite p R →
    ∀ d m : ℕ, ringKrullDim R = d → HasPDegree p (ResidueField R) m → HasPDegree p (FractionRing R) (d + m)

def KaehlerBasisOfPBasis : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), IsPBasis p t →
    ∃ b : Module.Basis ι R (KaehlerDifferential ℤ R), ∀ i, b i = KaehlerDifferential.D ℤ R (t i)

def ExistsUniqueTaylorMap : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), IsPBasis p t →
    ∃! T : R →+* MvPowerSeries ι R,
      (∀ i, T (t i) = algebraMap R (MvPowerSeries ι R) (t i) + MvPowerSeries.X i) ∧ ∀ g, MvPowerSeries.constantCoeff (T g) = g

def PBasisLiftUniqueOfNilpotent : Prop :=
  ∀ (R C : Type u) [CommRing R] [CommRing C] [CharP R p] [CharP C p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), IsPBasis p t →
    ∀ (N : Ideal C) (a : ℕ), N ^ a = ⊥ → ∀ (φ₀ : R →+* C ⧸ N) (v : ι → C),
      (∀ i, Ideal.Quotient.mk N (v i) = φ₀ (t i)) →
      ∃! φ : R →+* C, (Ideal.Quotient.mk N).comp φ = φ₀ ∧ ∀ i, φ (t i) = v i

def FormallySmoothOfPBasis : Prop :=
  ∀ (K : Type u) [CommRing K] [CharP K p] [Algebra (ZMod p) K] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K),
    IsPBasis p t → Algebra.FormallySmooth (ZMod p) K

def PBasisLiftUniqueOfAdicComplete : Prop :=
  ∀ (R C : Type u) [CommRing R] [CommRing C] [CharP R p] [CharP C p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), IsPBasis p t →
    ∀ (N : Ideal C), IsAdicComplete N C → ∀ (φ₀ : R →+* C ⧸ N) (v : ι → C),
      (∀ i, Ideal.Quotient.mk N (v i) = φ₀ (t i)) →
      ∃! φ : R →+* C, (Ideal.Quotient.mk N).comp φ = φ₀ ∧ ∀ i, φ (t i) = v i

def ExistsLiftModPowOfConductor : Prop :=
  ∀ (A C : Type u) [CommRing A] [IsDomain A] [CommRing C] [CharP A p] [CharP C p] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → A) (j : A),
    j ≠ 0 → (∀ a : A, ∃ b : (ι → Fin p) → A, j ^ p * a = ∑ I, pMonomial p τ I * b I ^ p) →
    ∀ ζ : C, IsAdicComplete (Ideal.span {ζ}) C → ζ ∈ nonZeroDivisors C →
    ∀ M m : ℕ, 1 ≤ m → 3 * p * m ≤ M →
    ∀ (φ₀ : A →+* C ⧸ Ideal.span {ζ ^ M}) (τs : ι → C) (js : C),
      (∀ i, Ideal.Quotient.mk _ (τs i) = φ₀ (τ i)) → Ideal.Quotient.mk _ js = φ₀ j → js ∣ ζ ^ m →
      ∃ φ : A →+* C, (∀ i, φ (τ i) = τs i) ∧
        ∀ (a : A) (c : C), Ideal.Quotient.mk _ c = φ₀ a → φ a - c ∈ Ideal.span {ζ ^ (M - p * m)}

def ExistsLiftModPowOfPIndepConductor : Prop :=
  ∀ (A C : Type u) [CommRing A] [IsDomain A] [CommRing C] [CharP A p] [CharP C p] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → A) (j : A),
    IsPIndependent p τ → j ≠ 0 → (∀ a : A, ∃ b : (ι → Fin p) → A, j ^ p * a = ∑ I, pMonomial p τ I * b I ^ p) →
    ∀ ζ : C, IsAdicComplete (Ideal.span {ζ}) C → ζ ∈ nonZeroDivisors C →
    ∀ M m : ℕ, 1 ≤ m → 3 * p * m ≤ M →
    ∀ (φ₀ : A →+* C ⧸ Ideal.span {ζ ^ M}) (τs : ι → C) (js : C),
      (∀ i, Ideal.Quotient.mk _ (τs i) = φ₀ (τ i)) → Ideal.Quotient.mk _ js = φ₀ j → js ∣ ζ ^ m →
      ∃ φ : A →+* C, (∀ i, φ (τ i) = τs i) ∧
        ∀ (a : A) (c : C), Ideal.Quotient.mk _ c = φ₀ a → φ a - c ∈ Ideal.span {ζ ^ (M - p * m)}

def RingHomEqOfValuationCloseConductor : Prop :=
  ∀ (A Ω : Type u) [CommRing A] [IsDomain A] [CharP A p] [Field Ω] [CharP Ω p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : ι → A) (j : A), (∀ a : A, ∃ b : (ι → Fin p) → A, j ^ p * a = ∑ I, pMonomial p τ I * b I ^ p) →
    ∀ (w : Valuation Ω NNReal) (φ ψ : A →+* Ω) (δ : NNReal), (∀ a, w (φ a) ≤ 1) → (∀ a, w (ψ a) ≤ 1) →
      (∀ i, φ (τ i) = ψ (τ i)) → (∀ a, w (φ a - ψ a) ≤ δ) → δ ^ (p - 1) < w (φ j) ^ p → φ = ψ

def RingHomEqOfValuationClosePBasis : Prop :=
  ∀ (K Ω : Type u) [CommRing K] [CharP K p] [Field Ω] [CharP Ω p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K), IsPBasis p t → ∀ (w : Valuation Ω NNReal) (φ ψ : K →+* Ω) (ρ : NNReal), ρ < 1 →
      (∀ g, w (φ g) ≤ 1) → (∀ g, w (ψ g) ≤ 1) → (∀ g, w (φ g - ψ g) ≤ ρ) → (∀ i, φ (t i) = ψ (t i)) → φ = ψ

def ExistsConductorPBasisLocalization : Prop :=
  ∀ (k A : Type u) [Field k] [CharP k p] [CommRing A] [IsDomain A] [CharP A p] [Algebra k A]
    [Algebra.FiniteType k A], IsFrobeniusFinite p k → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → A),
    IsPBasis p (algebraMap A (FractionRing A) ∘ τ) →
    ∃ j : A, j ≠ 0 ∧ (∀ a : A, ∃ b : (ι → Fin p) → A, j ^ p * a = ∑ I, pMonomial p τ I * b I ^ p) ∧
      IsPBasis p (algebraMap A (Localization.Away j) ∘ τ)

def RegularIffKaehlerLocallyGenerated : Prop :=
  ∀ (k A : Type u) [Field k] [CharP k p] [CommRing A] [IsDomain A] [CharP A p] [Algebra k A]
    [Algebra.FiniteType k A], IsFrobeniusFinite p k → ∀ D : ℕ, HasPDegree p (FractionRing A) D →
    ∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal) ↔
      ∃ (s : A) (g : Fin D → KaehlerDifferential ℤ A), s ∉ q.asIdeal ∧
        ∀ ω : KaehlerDifferential ℤ A, s • ω ∈ Submodule.span A (Set.range g)

def InjectiveOfPIndependentImage : Prop :=
  ∀ (S F : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Field F] [CharP S p] [CharP F p]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → S) (ψ : S →+* F), IsPBasis p t → IsPIndependent p (ψ ∘ t) → Function.Injective ψ

def ExistsFGPBasisSubalgebraBetween : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [CharP k p] [CharP F p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → F)
    (A S : Subalgebra k F) (j : F), IsFrobeniusFinite p k → A.FG → IsPIndependent p t → (∀ i, t i ∈ A) →
    PSpansWithin p (IntermediateField.adjoin k (A : Set F) : Set F) t →
    j ∈ A → j ≠ 0 → (∀ a ∈ A, ∃ b : (ι → Fin p) → F, (∀ I, b I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p t I * b I ^ p) →
    A ≤ S → PSpansWithin p (S : Set F) t →
    ∃ A' : Subalgebra k F, A'.FG ∧ A ≤ A' ∧ A' ≤ S ∧ (∀ x ∈ A', ∃ r : ℕ, j ^ r * x ∈ A) ∧ PSpansWithin p (A' : Set F) t

def RegularLocalizationOfPBasisSubalgebra : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [CharP k p] [CharP F p] {d m : ℕ}
    (A' S R : Subalgebra k F) (u : Fin d → S) (W : Fin m → S), IsFrobeniusFinite p k → A'.FG →
    IsPIndependent p (fun i => ((Fin.append u W i : S) : F)) → (∀ i, ((Fin.append u W i : S) : F) ∈ A') →
    PSpansWithin p (A' : Set F) (fun i => ((Fin.append u W i : S) : F)) → A' ≤ S →
    ∀ (_ : IsRegularLocalRing S), Ideal.span (Set.range u) = maximalIdeal S → ringKrullDim S = d →
    IsPIndependent p (residue S ∘ W) →
    (∀ x : F, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : F) ∈ A' ∧ IsUnit b ∧ x = a / b) →
    (IsRegularLocalRing R ∧ ringKrullDim R = d ∧
      (∀ x ∈ R, (x = 0 ∨ x⁻¹ ∉ R) ↔ ∃ c : Fin d → F, (∀ i, c i ∈ R) ∧ x = ∑ i, c i * (u i : F)) ∧
      PSpansWithin p (R : Set F) (fun i => ((Fin.append u W i : S) : F))) ∧
    ((∀ s : S, ∃ r : S, (r : F) ∈ R ∧ s - r ∈ maximalIdeal S) → IsAdicComplete (maximalIdeal S) S →
      ∀ x : F, x ∈ R ↔ x ∈ IntermediateField.adjoin k (A' : Set F) ∧ x ∈ S)

def IsPBasisOfUnitTransitionMatrix : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (τ t₀ : ι → R)
    (E : Matrix (ι → Fin p) (ι → Fin p) R), IsPBasis p τ →
    (∀ J, pMonomial p t₀ J = ∑ I, pMonomial p τ I * E J I ^ p) → IsUnit E.det → IsPBasis p t₀

def PBasisNormedUniqueness : Prop := RingHomEqOfValuationCloseConductor.{u} p ∧ RingHomEqOfValuationClosePBasis.{u} p

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
