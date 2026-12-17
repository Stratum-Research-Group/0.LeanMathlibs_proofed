import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ]

def RegularLocalSubalgebraIsNormal : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] (R : Subalgebra Λ K) (n : ℕ) (x : Fin n → K),
  (∀ z : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ z = a / b) → IsLocalSubalgebra R → IsNoetherianRing R → (∀ i, x i ∈ R) → nonUnitsIn R = spanIn R (Set.range x) →
  ringKrullDim R = ((n : ℕ) : WithBot ℕ∞) → IsNormal R

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def SncLocusTorusStable : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D) (A : Subalgebra Λ D.Hp.K),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → D.Hp.F.G.IsHomogeneous A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace → A ≤ P.η →
  ∀ (s : Finset (Fin (D.j + 1) → ℤ)) (a : (Fin (D.j + 1) → ℤ) → P.η),
    (∀ l ∈ s, (a l : D.Hp.K) ∈ A ∧ (a l : D.Hp.K) ∈ D.Hp.F.G.pc l) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (imageInResidueField P.η P.ρ A) (P.ρ (∑ l ∈ s, a l))) ⊆ P.divisorSpace →
    ∀ l ∈ s, P.ρ (a l) ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (imageInResidueField P.η P.ρ A) (P.ρ (a l))) ⊆ P.divisorSpace

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
