import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

def IsCentredInChart (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t) (w₀ : LocalSeminorm Λ S.K) (b : Fin (S.N + 1)) : Prop :=
  ∃ R ∈ S.F.X, w₀.IsCentredAt R ∧ ∀ i, ∃ y : S.e.η, (y : S.KY) = S.s i / S.s b ∧ S.e.ρ y ∈ R

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsCentredChart : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t), ∀ w₀ ∈ S.F.normSphere, ∃ b, IsCentredInChart S w₀ b

def PullbackFormIdealPrincipal : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {j : ℕ} (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (d : ℕ)
  (P : MvPolynomial (Fin (S.N + 1)) Λ), P.IsHomogeneous d →
  (∃ a, (∀ i, S.s i / S.s a ∈ ym.η) ∧ ∃ y : ym.η, (y : S.KY) = MvPolynomial.aeval S.s P / S.s a ^ d ∧ ym.ρ y ≠ 0) →
  IsCoherentIdeal H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (formIdeal S.s d P)) ∧
  H.F.G.IsHomogeneousIdeal H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (formIdeal S.s d P)) ∧
  (∀ R ∈ H.F.X, ∃ a, ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) ∧
  ∀ R ∈ H.F.X, ∀ a, (∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) →
    ∃ y : ym.η, (y : S.KY) = MvPolynomial.aeval S.s P / S.s a ^ d ∧ ym.ρ y ≠ 0 ∧
      pullbackAlong S.FY.X ym.η ym.ρ (formIdeal S.s d P) R = spanIn R {ym.ρ y}

def LiftPointProperties : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ)
  (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
  IsInductionLevel fd XT j H ym xm C → ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X →
    PointOverResidue xm.η xm.ρ wH w' →
    idealNorm H.F.X H.F.π wH = idealNorm S.F.X S.F.π w₀ ∧ (1 : H.K) ∈ H.F.π wH.R ∧ (∃ x ∈ H.F.X, wH.IsCentredAt x) ∧
    (∀ (y : S.e.η) (z : ym.η), (z : S.KY) = y → ym.ρ z ∈ wH.R → wH.v (ym.ρ z) = w₀.v (S.e.ρ y)) ∧
    ∀ b, IsCentredInChart S w₀ b → ∀ x ∈ H.F.X, wH.IsCentredAt x →
      ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ x

def SupportInChartOfCentred : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (b : Fin (S.N + 1)), IsCentredInChart S S.w b →
  ∀ i, S.s i / S.s b ∈ S.wY.R

def LiftsNonempty : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (XT : BlowupTorsorTower S) (j : ℕ), ∀ w₀ ∈ S.F.normSphere, (XT.lifts j w₀).Nonempty

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
