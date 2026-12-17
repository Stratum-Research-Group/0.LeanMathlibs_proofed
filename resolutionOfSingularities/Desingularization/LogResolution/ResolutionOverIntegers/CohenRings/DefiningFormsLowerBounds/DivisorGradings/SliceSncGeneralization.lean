import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def LiftOffBoundary : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ w₀ ∈ D.C', ∀ w' ∈ D.XT.lifts (D.j + 1) w₀, ∀ wHp : LocalSeminorm Λ D.Hp.K, wHp.R ∈ D.Hp.F.X → PointOverResidue P.ξ P.fiberResidueMap wHp w' →
    (1 : D.Hp.K) ∈ D.Hp.F.π wHp.R

def SliceIsStrictNormalCrossings : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ x ∈ D.blowupSpace, x ≤ P.η → ∀ m f' : D.Hp.K, m ∈ boundaryMonoid (pullback D.Hp.F.X D.Hp.F.π) x → f' ∈ x →
    pullback D.Hp.F.X D.formIdeal x = spanIn x {m * f'} →
    (∃ L : LogCoordinates x (pullback D.Hp.F.X D.Hp.F.π x), IsPositiveOrthant L ∧ f' ∈ Set.range L.y) →
    IsStrictNormalCrossingsPrincipal P.boundaryIdeal (imageInResidueField P.η P.ρ x)

def SliceSncGeneralization : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ x ∈ D.blowupSpace, ∀ R ∈ D.blowupSpace, x ≤ R → R ≤ P.η → (1 : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π R →
    IsStrictNormalCrossingsPrincipal P.boundaryIdeal (imageInResidueField P.η P.ρ x) → IsStrictNormalCrossingsPrincipal P.boundaryIdeal (imageInResidueField P.η P.ρ R)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
