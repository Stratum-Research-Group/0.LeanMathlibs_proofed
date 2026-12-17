import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def TorsorPointHasCenter : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t), ∀ w₀ ∈ D.C', ∀ w'' ∈ D.XT.lifts D.j w₀,
  ∀ wH : LocalSeminorm Λ D.H.K, wH.R ∈ D.H.F.X → PointOverResidue D.xm.η D.xm.ρ wH w'' → (∃ R ∈ D.H.F.X, wH.IsCentredAt R) →
  ∀ wHp : LocalSeminorm Λ D.Hp.K, wHp.R ∈ D.Hp.F.X → wHp.RestrictsTo wH → wHp.v D.Tp ^ D.S.radiusExponent = idealNorm D.S.F.X D.S.F.π w₀ →
    ∃ R ∈ D.Hp.F.X, wHp.IsCentredAt R

def SpecializesGenericTorsorPoint : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D),
  ∀ R' ∈ D.Hp.F.X, (1 : D.Hp.K) ∈ D.Hp.F.π R' → comapBase (K := D.H.K) R' ≤ D.xm.η → R' ≤ X.ξ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
