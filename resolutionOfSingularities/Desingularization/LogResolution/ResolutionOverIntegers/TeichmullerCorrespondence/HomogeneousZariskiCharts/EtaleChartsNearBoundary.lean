import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedPresentations
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

def ExistsFrameOfWeightedQuotient (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (w : ι → (Fin n → ℤ)) (I : Ideal (MvPolynomial ι Λ)) (g : MvPolynomial ι Λ)
    (d : Fin n → ℤ) (p : ℕ),
    I.IsPrime → Function.Injective (algebraMap Λ (MvPolynomial ι Λ ⧸ I)) →
    (∃ G : Set (MvPolynomial ι Λ), I = Ideal.span G ∧ ∀ x ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w x e) →
    p.Prime → ¬ IsUnit (p : Λ) → (p : MvPolynomial ι Λ) ∈ Ideal.span {g} ⊔ I → MvPolynomial.IsWeightedHomogeneous w g d →
    (∀ (Q : Ideal (MvPolynomial ι Λ ⧸ I)) [Q.IsPrime], IsSncAtPrime Q (Ideal.Quotient.mk I g)) →
    (∀ Q : Ideal (MvPolynomial ι Λ), Q.IsPrime → I ≤ Q → ∃ (s t : MvPolynomial ι Λ) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧
      MvPolynomial.IsWeightedHomogeneous w s e ∧ MvPolynomial.IsWeightedHomogeneous w t (e - d)) →
    ∃ (K₃ : Type u) (_ : Field K₃) (_ : Algebra Λ K₃) (_ : FaithfulSMul Λ K₃) (F₃ : EquivariantBoundaryVariety Λ K₃ n)
      (AA : Subalgebra Λ K₃) (j : (MvPolynomial ι Λ ⧸ I) ≃ₐ[Λ] AA),
      IsNormalAffineChart AA ∧ F₃.X = spec AA ∧ F₃.p = p ∧
      (∀ R ∈ F₃.X, IsStrictNormalCrossingsPrincipal (pullback F₃.X F₃.π) R) ∧
      (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {((j (Ideal.Quotient.mk I g) : AA) : K₃)}) ∧
      (∀ l x, MvPolynomial.IsWeightedHomogeneous w x l → ((j (Ideal.Quotient.mk I x) : AA) : K₃) ∈ F₃.G.pc l)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
