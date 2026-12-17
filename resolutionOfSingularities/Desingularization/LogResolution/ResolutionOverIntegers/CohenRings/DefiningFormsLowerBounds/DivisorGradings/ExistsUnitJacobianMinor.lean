import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (evalAffineChart dehomogenize)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift (IsDualToCoordinates jacobianMinor frobeniusDerivativeMinor)
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

def ExistsMinorValuationGt (φ : Λ →+* Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t) {c : ℕ} (fd : DefiningForms S c)
    (b : Fin (S.N + 1)) (r : ℝ) (w₀ : LocalSeminorm Λ S.K) : Prop :=
  (IsUnitIn S.wY.R (p : S.KY) ∧ ∃ sel : Fin c → Fin (e + m + S.N), ∃ y : S.e.η,
      (y : S.KY) = evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => dehomogenize b (fd.P k)) sel) ∧
      r < w₀.v (S.e.ρ y)) ∨
  (¬ IsUnitIn S.wY.R (p : S.KY) ∧ ∃ dF : Fin c → MvPolynomial (Fin S.N) Λ,
      (∀ k, (p : MvPolynomial (Fin S.N) Λ) * dF k =
        MvPolynomial.expand p (MvPolynomial.map φ (dehomogenize b (fd.P k))) - dehomogenize b (fd.P k) ^ p) ∧
      ∃ sel : Fin c → Fin (e + m + S.N + 1), ∃ y : S.e.η,
        (y : S.KY) = evalAffineChart S.s b (frobeniusDerivativeMinor p D (fun k => dehomogenize b (fd.P k)) dF sel) ∧ r < w₀.v (S.e.ρ y))

def ExistsMinorValuationGtWithNormPLtPow (φ : Λ →+* Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t) {c : ℕ} (fd : DefiningForms S c)
    (b : Fin (S.N + 1)) (δ₀ : ℝ) (w₀ : LocalSeminorm Λ S.K) : Prop :=
  (IsUnitIn S.wY.R (p : S.KY) ∧ ∃ sel : Fin c → Fin (e + m + S.N), ∃ y : S.e.η,
      (y : S.KY) = evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => dehomogenize b (fd.P k)) sel) ∧
      δ₀ < w₀.v (S.e.ρ y)) ∨
  (¬ IsUnitIn S.wY.R (p : S.KY) ∧ ∃ dF : Fin c → MvPolynomial (Fin S.N) Λ,
      (∀ k, (p : MvPolynomial (Fin S.N) Λ) * dF k =
        MvPolynomial.expand p (MvPolynomial.map φ (dehomogenize b (fd.P k))) - dehomogenize b (fd.P k) ^ p) ∧
      ∃ sel : Fin c → Fin (e + m + S.N + 1), ∃ y : S.e.η,
        (y : S.KY) = evalAffineChart S.s b (frobeniusDerivativeMinor p D (fun k => dehomogenize b (fd.P k)) dF sel) ∧ δ₀ < w₀.v (S.e.ρ y) ∧
        w₀.v (p : S.K) < δ₀ ^ p)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsUnitJacobianMinor : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
  ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (a : Fin (S.N + 1)), (∀ b, S.s b / S.s a ∈ S.wY.R) →
  (IsUnitIn S.wY.R (p : S.KY) → ∃ sel : Fin c → Fin (e + m + S.N),
      IsUnitIn S.wY.R (evalAffineChart S.s a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => dehomogenize a (fd.P k)) sel))) ∧
  (¬ IsUnitIn S.wY.R (p : S.KY) → ∀ dF : Fin c → MvPolynomial (Fin S.N) Λ,
      (∀ k, (p : MvPolynomial (Fin S.N) Λ) * dF k =
        MvPolynomial.expand p (MvPolynomial.map φ (dehomogenize a (fd.P k))) - dehomogenize a (fd.P k) ^ p) →
      ∃ sel : Fin c → Fin (e + m + S.N + 1), IsUnitIn S.wY.R (evalAffineChart S.s a (frobeniusDerivativeMinor p D (fun k => dehomogenize a (fd.P k)) dF sel)))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
