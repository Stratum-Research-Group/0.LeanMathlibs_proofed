import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianIdealConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CommonChartRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def JacobianNormEqOneAtPoints : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (U : PointSpace Λ K) (P : UntiltPoint Vp Λ K t), P ∈ boundaryPoints (Vp := Vp) (t := t) F U → IsSncInvariantOpen F U →
    ∀ (c' c'' : ZariskiChart p (frameBoundaryIdeal F) U) (h : c'.n = c''.n) (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C) (D : c''.S)
      (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O),
      c'.A ≤ c''.A → (∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (M.Φ s) = c''.fch.ι ⟨a, ha'⟩) → IsJacobianElement Vp c' c'' h M D →
      IsChartLift c'' (AlgHom.id Λ K) P j'' τ'' → (untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D) : ℝ) = 1
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianNormEqOneOfBaseGerm : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), JacobianNormEqOneAtPoints V t (T.X' i).F
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def CommonChartRefinementOfBaseGermOfPrincipal : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    (∀ R ∈ B.F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt B.F.π R) → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)),
      ExistsCommonChartRefinement (Vp := V) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) (T.X' i).F

def JacobianChartIndependentOfBaseGermOfPrincipal : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    (∀ R ∈ B.F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt B.F.π R) → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)),
      JacobianNormIndependentOfCharts (Vp := V) (t := t) (T.X' i).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
