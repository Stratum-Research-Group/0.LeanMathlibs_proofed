import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousBasicOpenNeighborhoods
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsDomain Λ]

def StrictNormalCrossingsOfHomogeneousPart : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (n : ℕ) (G : TorusGrading Λ K n)
  (B : Subalgebra Λ K) (π : IdealSheaf Λ K) (S : Set K), B.FG → IsFractionField B → G.IsHomogeneous B → S.Finite → IsGeneratedOn B π S →
  (∀ f ∈ S, IsHomogeneous G f) → ∀ q q0 : Ideal B, q.IsPrime → q0.IsPrime → q0 ≤ q →
  (∀ x : B, IsHomogeneous G (x : K) → x ∈ q → x ∈ q0) →
  (∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : K) ∈ G.pc l) →
    ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0) →
  IsStrictNormalCrossingsPrincipal π (localizationAt B q0) → IsStrictNormalCrossingsPrincipal π (localizationAt B q)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def MemDivisorOfHomogeneousPart : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D) (A : Subalgebra Λ D.Hp.K),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → D.Hp.F.G.IsHomogeneous A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace → A ≤ P.η →
  ∀ q q0 : Ideal (imageInResidueField P.η P.ρ A), q.IsPrime → q0.IsPrime → q0 ≤ q →
    (∀ x : imageInResidueField P.η P.ρ A, (∃ l, (x : P.K') ∈ P.gradingPiece l) → x ∈ q → x ∈ q0) →
    (∀ (s : Finset (Fin (D.j + 1) → ℤ)) (c : (Fin (D.j + 1) → ℤ) → imageInResidueField P.η P.ρ A),
      (∀ l ∈ s, (c l : P.K') ∈ P.gradingPiece l) → ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0) →
    localizationAt (imageInResidueField P.η P.ρ A) q0 ∈ P.divisorSpace → localizationAt (imageInResidueField P.η P.ρ A) q ∈ P.divisorSpace

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
