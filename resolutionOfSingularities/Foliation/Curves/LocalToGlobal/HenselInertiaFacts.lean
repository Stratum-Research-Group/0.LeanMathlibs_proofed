import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

def fractionSet {L : Type*} [Field L] (A : Subring L) : Set L :=
  {x | ∃ a b : A, b ≠ 0 ∧ x * b = a}

def localizationSet {L : Type*} [Field L] (A : Subring L) (P : Ideal A) : Set L :=
  {x | ∃ a s : A, s ∉ P ∧ x * s = a}

def KrullHeightOneDVRIntersection : Prop :=
  ∀ (L : Type u) [Field L] (A : Subring L) [IsNoetherianRing A] [IsIntegrallyClosed A],
    (∀ P : Ideal A, P.IsPrime → P.height = 1 →
      ∃ t : A, t ∈ P ∧ t ≠ 0 ∧ ∀ x ∈ fractionSet A, x ≠ 0 → ∃ k : ℤ,
        x * (t : L) ^ (-k) ∈ localizationSet A P ∧ (x * (t : L) ^ (-k))⁻¹ ∈ localizationSet A P) ∧
    (∀ x ∈ fractionSet A, (∀ P : Ideal A, P.IsPrime → P.height = 1 → x ∈ localizationSet A P) →
      x ∈ A)

def EssEtaleOverReducedIsReduced : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B], Algebra.EssentiallyEtale A B →
    ∀ p : Ideal A, p.IsPrime → (p.map (algebraMap A B)).IsRadical

def InertiaRestrictionSurjective : Prop :=
  ∀ (P F N : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field F] [Field N]
    [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]
    [FiniteDimensional F N] [IsGalois F N] (F1 : IntermediateField F N) [Normal F F1]
    (NN : Ideal (integralClosure P N)) [NN.IsPrime] (τ : F1 ≃ₐ[F] F1),
    (∀ x y : integralClosure P N, (x : N) ∈ F1 → (y : N) ∈ F1 →
      (∀ hx : (x : N) ∈ F1, (y : N) = ((τ ⟨(x : N), hx⟩ : F1) : N)) → y - x ∈ NN) →
    ∃ σ : N ≃ₐ[F] N, σ.restrictNormal F1 = τ ∧
      ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN

end Foliation.Curves.LocalToGlobal
