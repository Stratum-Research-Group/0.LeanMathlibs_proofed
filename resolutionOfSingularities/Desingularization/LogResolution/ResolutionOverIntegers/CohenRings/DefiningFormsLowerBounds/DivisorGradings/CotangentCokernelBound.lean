import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def FormIdealNormContinuous : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : EmbeddedPointData.{u} Λ p e t) (e' m' : ℕ)
  (D : MvPolynomial (Fin (S.N + 1)) Λ), D.IsHomogeneous e' →
  ∃ J : IdealSheaf Λ S.K, IsCoherentIdeal S.F.X J ∧ IsCosupportedIn S.F.X J S.F.π ∧
    ∀ w' ∈ S.F.normSphere, ∀ (b : Fin (S.N + 1)) (x : S.e.η),
      (x : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D →
      (∃ R ∈ S.F.X, w'.IsCentredAt R ∧ ∀ i, ∃ y : S.e.η, (y : S.KY) = S.s i / S.s b ∧ S.e.ρ y ∈ R) →
      idealNorm S.F.X J w' = max (w'.v (S.e.ρ x)) (idealNorm S.F.X S.F.π w' ^ m')

end

section
variable (p : ℕ) [Fact p.Prime]

def CotangentMatrixCokernelBound : Prop :=
  ∀ (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    (d m a : ℕ) (Et : Fin d → c.S) (Tt : Fin m → c.S) (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O)
    (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (b : Fin d → O) (qE : Fin d → WittVector p O)
    (bT : Fin m → O) (qT : Fin m → WittVector p O),
    UntiltFieldIsValued V → IsLift V c.C j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J →
    (∀ v : Fin c.n → c.S ⧸ Ideal.span {c.C.definingEquation p},
      (Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) c.C.monomial) ^ a • v ∈
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivSpanSubmodule (c.C.definingEquation p) (c.C.logDerivation Fact.out) (Fin.append Et Tt)) →
    (∀ i, MvPowerSeries.constantCoeff (J (Et i)) = WittVector.teichmuller p (b i) + qE i * j (c.C.definingEquation p)) →
    (∀ l, MvPowerSeries.constantCoeff (J (Tt l)) = WittVector.teichmuller p (bT l) + qT l * j (c.C.definingEquation p)) →
    ∃ ψ : Matrix (Fin (d + 1 + m)) (Fin c.n) (UntiltRing V (MvPowerSeries.constantCoeff (J (c.C.definingEquation p)))),
      cotangentMatrix V (J (c.C.definingEquation p)) (fun i => J (Et i)) qE (fun l => J (Tt l)) qT * ψ =
        (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.constantCoeff (J (c.C.definingEquation p))}) (j c.C.monomial) ^ (a + 1)) •
          (1 : Matrix (Fin c.n) (Fin c.n) (UntiltRing V (MvPowerSeries.constantCoeff (J (c.C.definingEquation p)))))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
