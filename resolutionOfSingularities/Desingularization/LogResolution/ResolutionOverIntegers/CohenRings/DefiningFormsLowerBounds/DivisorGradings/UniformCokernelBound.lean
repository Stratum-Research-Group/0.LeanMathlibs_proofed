import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def CokernelBoundOnChart {S : EmbeddedPointData.{u} Λ p e t} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j} (ym : EquivariantMapToProductAffineSpace S H) (b : Fin (S.N + 1)) (a' : ℕ)
    (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X) : Prop :=
  ∃ (Lt : Fin (e + m) → ch.S) (Yt : Fin S.N → ch.S) (Tt : Fin j → ch.S),
    (∀ i, Ideal.Quotient.mk _ (Lt i) = ch.fch.ι (algebraMap Λ ch.A (Fin.append s t i))) ∧
    (∀ i, ∃ y : ym.η, (y : S.KY) = S.s (b.succAbove i) / S.s b ∧ ∃ h : ym.ρ y ∈ ch.A,
      Ideal.Quotient.mk _ (Yt i) = ch.fch.ι ⟨ym.ρ y, h⟩) ∧
    (∀ l, ∃ h : ym.T l ∈ ch.A, Ideal.Quotient.mk _ (Tt l) = ch.fch.ι ⟨ym.T l, h⟩) ∧
    ∀ v : Fin ch.n → ch.S ⧸ Ideal.span {ch.C.definingEquation p},
      (Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) ch.C.monomial) ^ a' • v ∈
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivSpanSubmodule (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) (Fin.append Lt (Fin.append Yt Tt))

def CokernelBoundNearBoundary {S : EmbeddedPointData.{u} Λ p e t} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j} (ym : EquivariantMapToProductAffineSpace S H) (b : Fin (S.N + 1)) (a' : ℕ) : Prop :=
  ∀ x ∈ H.F.X, (1 : H.K) ∉ H.F.π x → (∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ x) →
    ∃ ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X, x ∈ spec ch.A ∧ CokernelBoundOnChart Λ p s t ym b a' ch

def ExistsUniformCokernelBound : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (S : EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ) (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H)
    (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)), IsInductionLevel fd XT j H ym xm C → ∀ b : Fin (S.N + 1),
  ∃ a' : ℕ, CokernelBoundNearBoundary Λ p s t ym b a'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
