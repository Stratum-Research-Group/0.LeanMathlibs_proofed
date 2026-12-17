import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

def IsSncAtPrime {D : Type u} [CommRing D] (Q : Ideal D) [Q.IsPrime] (g : D) : Prop :=
  IsRegularLocalRing (Localization.AtPrime Q) ∧
    ∃ (s : ℕ) (x : Fin s → Localization.AtPrime Q) (α : Fin s → ℕ), IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧
      Ideal.span {algebraMap D (Localization.AtPrime Q) g} = Ideal.span {∏ l, x l ^ α l}

def GradedChartBoundaryProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (n : ℕ) (F : EquivariantBoundaryVariety Λ K n) (A : Subalgebra Λ K)
    (g : A) (d : Fin n → ℤ),
    IsNormalAffineChart A → F.X = spec A → F.G.IsHomogeneous A → ((g : A) : K) ∈ F.G.pc d →
    (∀ R ∈ F.X, pullback F.X F.π R = spanIn R {((g : A) : K)}) →
    (IsBoundaryConnected F → ∀ e : A, (∃ m : ℕ, (e ^ 2 - e) ^ m ∈ Ideal.span {g}) →
        (∃ m : ℕ, e ^ m ∈ Ideal.span {g}) ∨ (∃ m : ℕ, (1 - e) ^ m ∈ Ideal.span {g})) ∧
    ((∃ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R) → ¬ IsUnit g) ∧
    (∀ Q : Ideal A, Q.IsPrime → ∃ (s t : A) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧
        ((s : A) : K) ∈ F.G.pc e ∧ ((t : A) : K) ∈ F.G.pc (e - d))

def ExistsFrameOfGradedSncDomain (kb : Type u) [Field kb] : Prop :=
  ∀ (D : Type u) [CommRing D] [IsDomain D] [Algebra kb D] (n : ℕ) (𝒟 : (Fin n → ℤ) → Submodule kb D)
    [GradedAlgebra 𝒟] (g : D) (d : Fin n → ℤ) (p : ℕ),
    Algebra.FiniteType kb D → p.Prime → ((p : kb) = 0) → g ∈ 𝒟 d → g ≠ 0 →
    (∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q g) →
    (∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧ t ∈ 𝒟 (e - d)) →
    ∃ (Kb : Type u) (_ : Field Kb) (_ : Algebra kb Kb) (_ : FaithfulSMul kb Kb) (Fb : EquivariantBoundaryVariety kb Kb n)
      (AAb : Subalgebra kb Kb) (j : D ≃ₐ[kb] AAb),
      IsNormalAffineChart AAb ∧ Fb.X = spec AAb ∧ Fb.p = p ∧
      (∀ R ∈ Fb.X, IsStrictNormalCrossingsPrincipal (pullback Fb.X Fb.π) R) ∧
      (∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {((j g : AAb) : Kb)}) ∧
      (∀ l, ∀ x ∈ 𝒟 l, ((j x : AAb) : Kb) ∈ Fb.G.pc l) ∧
      (¬ IsUnit g → ∃ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
