import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

open IsLocalRing LaurentPolynomial

structure IdealFiltration (A : Type*) [CommRing A] where
  F : ℕ → Ideal A
  zero : F 0 = ⊤
  anti : Antitone F
  mul : ∀ i j, F i * F j ≤ F (i + j)

variable {A : Type*} [CommRing A]

noncomputable def extendedReesAlgebra (F : IdealFiltration A) : Subalgebra A (LaurentPolynomial A) :=
  Algebra.adjoin A ({T (-1)} ∪ {x | ∃ n : ℕ, ∃ a ∈ F.F n, x = C a * T (n : ℤ)})

noncomputable def invT (F : IdealFiltration A) : extendedReesAlgebra F :=
  ⟨T (-1), Algebra.subset_adjoin (Or.inl rfl)⟩

abbrev associatedGraded (F : IdealFiltration A) := extendedReesAlgebra F ⧸ Ideal.span {invT F}

def KrullDimAssociatedGradedEq.{u} : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (F : IdealFiltration A),
    F.F 1 ≤ maximalIdeal A → IsNoetherianRing (extendedReesAlgebra F) →
      ringKrullDim (associatedGraded F) = ringKrullDim A

def FlatQuotientOfWeaklyRegularClosedFiber.{u} : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (f : List B), (∀ x ∈ f, x ∈ maximalIdeal B) →
      RingTheory.Sequence.IsWeaklyRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) f →
        Module.Flat A (B ⧸ Ideal.ofList f)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension
