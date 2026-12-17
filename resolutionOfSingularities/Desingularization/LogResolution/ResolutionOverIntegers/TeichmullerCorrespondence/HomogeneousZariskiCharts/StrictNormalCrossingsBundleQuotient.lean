import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartsNearBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

def RingStrictNormalCrossingsOfChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (π : IdealSheaf Λ K) (g : A),
    IsNormalAffineChart A → (∀ R ∈ spec A, IsStrictNormalCrossingsPrincipal π R) → (∀ R ∈ spec A, π R = spanIn R {((g : A) : K)}) →
    ∀ (Q : Ideal A) [Q.IsPrime], IsSncAtPrime Q g

def StrictNormalCrossingsLiftsToBundleQuotient : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (r N₀ m' : ℕ) (A : Type u) [CommRing A]
    (ψ₀ : PresentationRing Λ r N₀ →+* A) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (g : PresentationRing Λ r N₀),
    Function.Surjective ψ₀ → RingHom.ker ψ₀ = II →
    II.IsPrime → (symmetricAlgebraIdeal II E).IsPrime → (symmetricAlgebraIdeal II E).comap (symInclusion (m' := m')).toRingHom = II →
    (∀ (Q : Ideal (PresentationRing Λ r N₀)), Q.IsPrime → II ≤ Q →
      ∃ (h : PresentationRing Λ r N₀) (J : Finset (Fin m')), h ∉ Q ∧
        (∀ i, i ∉ J → ∃ (k : ℕ) (c : Fin m' → PresentationRing Λ r N₀),
          symInclusion (m' := m') h ^ k * symVar i - ∑ j ∈ J, symInclusion (m' := m') (c j) * symVar j ∈ symmetricAlgebraIdeal II E) ∧
        (∀ q : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ, symSubsetEval J q ∈ symmetricAlgebraIdeal II E →
          ∃ k : ℕ, symBaseInclusion J h ^ k * q ∈ Ideal.map (symBaseInclusion J) II)) →
    (∀ (Q : Ideal A) [Q.IsPrime], IsSncAtPrime Q (ψ₀ g)) →
    ∀ (Q : Ideal (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E)) [Q.IsPrime],
      IsSncAtPrime Q (Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') g))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
