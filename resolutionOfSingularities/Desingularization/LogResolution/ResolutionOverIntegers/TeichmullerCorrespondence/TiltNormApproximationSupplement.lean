import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
section
open NNReal Polynomial
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLiftOfPerfectRing (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* R),
    ∃! j : S →+* WittVector p R, WittVector.constantCoeff.comp j = τ ∧
      ∀ i, j (C.coord i) = WittVector.teichmuller p (τ (C.coord i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h : S) (m : ℕ), ∃ (s : ℕ) (c : S), ∀ (τ : S →+* O) (jτ : S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
    (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ m)) ^ (p ^ s) =
      max (V.v (τ c)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ (m * p ^ s))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (r : ℝ≥0)
    (h : S) : ℝ≥0 :=
  sSup {x | ∃ (j' : S →+* WittVector p O) (τ₀' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' ≤ r ∧ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' h)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint (j j' : S →+* WittVector p O) (FF : S) : Prop :=
  Ideal.span {j' FF} = Ideal.span {j FF} ∧ ∀ s, j s - j' s ∈ Ideal.span {j FF}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (c : S) (m : ℕ), ∃ (D : ℕ) (a : Fin D → S), 1 ≤ D ∧
    ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
      ∃ lam : Fin D → WittVector p O,
        (X ^ D + ∑ i : Fin D, Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (C.equation p)}) (j (a i))) *
            X ^ (D - 1 - (i : ℕ)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (C.equation p)))[X]) =
          ∏ k : Fin D, (X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (C.equation p)}) (lam k))) ∧
        (∀ k, ∃ (τ' : S →+* O) (jτ' : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jτ' ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (C.equation p) ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam k - WittVector.teichmuller p (τ' c)) ≤
            V.v (∏ i, τ₀ i ^ C.α i) ^ m) ∧
        (∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jτ' →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (C.equation p) →
          ∃ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam k - WittVector.teichmuller p (τ' c)) ≤
            V.v (∏ i, τ₀ i ^ C.α i) ^ m)

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
