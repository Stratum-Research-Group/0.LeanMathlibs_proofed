import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal Polynomial
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUniqueTeichmullerLiftToWittVectors (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* R),
    ∃! j : S →+* WittVector p R, WittVector.constantCoeff.comp j = τ ∧
      ∀ i, j (C.coord i) = WittVector.teichmuller p (τ (C.coord i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltNormPowEqTiltNorm (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) (m : ℕ), ∃ (s : ℕ) (c : S),
    ∀ (τ : S →+* O) (jτ : S →+* WittVector p O),
    IsTiltPoint V C τ → IsTeichmullerLift C τ jτ →
    (max (untiltNorm V (jτ (C.definingEquation p)) (jτ h)) (V.v (boundaryMonomialAt C τ) ^ m)) ^ (p ^ s) =
      max (V.v (τ c)) (V.v (boundaryMonomialAt C τ) ^ (m * p ^ s))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (r : ℝ≥0) (h : S) : ℝ≥0 :=
  sSup {x | ∃ (j' : S →+* WittVector p O) (τ₀' : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀' ∧
    IsDistinguished V (j' (C.definingEquation p)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ≤ r ∧ x = untiltNorm V (j' (C.definingEquation p)) (j' h)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) (m : ℕ) (γ : Fin n → ℕ), (∀ i ∈ C.xs, 1 ≤ γ i) →
    (∀ i ∉ C.xs, γ i = 0) →
    ∃ (s : ℕ) (c : Finset S), ∀ (τ : S →+* O) (jτ : S →+* WittVector p O),
      IsTiltPoint V C τ → IsTeichmullerLift C τ jτ →
      (max (supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h) (V.v (boundaryMonomialAt C τ) ^ m)) ^ (p ^ s) =
        max (c.sup fun c' => V.v (τ c')) (V.v (boundaryMonomialAt C τ) ^ (m * p ^ s))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint (j j' : S →+* WittVector p O) (FF : S) : Prop :=
  Ideal.span {j' FF} = Ideal.span {j FF} ∧ ∀ s, j s - j' s ∈ Ideal.span {j FF}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsSplitPolynomialApproximatingTilts (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (c : S) (m : ℕ), ∃ (D : ℕ) (a : Fin D → S), 1 ≤ D ∧
    ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ →
      IsDistinguished V (j (C.definingEquation p)) →
      ∃ lam : Fin D → WittVector p O,
        (X ^ D + ∑ i : Fin D, Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (j (a i))) *
            X ^ (D - 1 - (i : ℕ)) : (UntiltRing V (j (C.definingEquation p)))[X]) =
          ∏ k : Fin D, (X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (lam k))) ∧
        (∀ k, ∃ (τ' : S →+* O) (jτ' : S →+* WittVector p O), IsTiltPoint V C τ' ∧ IsTeichmullerLift C τ' jτ' ∧
          DefinesSamePoint j jτ' (C.definingEquation p) ∧
          untiltNorm V (j (C.definingEquation p)) (lam k - WittVector.teichmuller p (τ' c)) ≤
            V.v (∏ i, τ₀ i ^ C.α i) ^ m) ∧
        (∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), IsTiltPoint V C τ' → IsTeichmullerLift C τ' jτ' →
          DefinesSamePoint j jτ' (C.definingEquation p) →
          ∃ k, untiltNorm V (j (C.definingEquation p)) (lam k - WittVector.teichmuller p (τ' c)) ≤
            V.v (∏ i, τ₀ i ^ C.α i) ^ m)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
