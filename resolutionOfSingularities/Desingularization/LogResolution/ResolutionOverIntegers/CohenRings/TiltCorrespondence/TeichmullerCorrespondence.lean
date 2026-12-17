import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) : O := ∏ i, τ (C.coord i) ^ C.α i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) : Prop :=
  boundaryMonomialAt C τ ≠ 0 ∧ V.v (boundaryMonomialAt C τ) < 1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (j : S →+* WittVector p O) : Prop :=
  WittVector.constantCoeff.comp j = τ ∧ ∀ i, j (C.coord i) = WittVector.teichmuller p (τ (C.coord i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O) : Prop :=
  IsTiltPoint V C τ ∧
  (∀ i ∈ C.xs, untiltNorm V (j (C.definingEquation p)) (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
      V.v (boundaryMonomialAt C τ) * V.v (τ (C.coord i))) ∧
  ∀ s, j s - WittVector.teichmuller p (τ s) ∈
    Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltUniformlyNear (V : PerfectCompleteValuation p O) (τ τ' : S →+* O) : Prop :=
  ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, V.v (τ' s - τ s) ≤ V.v ϖ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ τ' : S →+* O) : ℝ≥0 :=
  Finset.univ.sup fun i => V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logFactor i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUniqueTeichmullerLift (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O), ∃! j : S →+* WittVector p O, IsTeichmullerLift C τ j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLiftIsChartLift (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (j : S →+* WittVector p O), IsTiltPoint V C τ → IsTeichmullerLift C τ j →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j (fun i => τ (C.coord i)) ∧ IsDistinguished V (j (C.definingEquation p))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTeichmullerApproximation (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (Bb : Type u) [CommRing Bb] [CharP Bb p] [PerfectRing Bb p] (f : Bb) (G z : WittVector p Bb) (m : ℕ),
    ∃ c : Bb, ∀ τ : Bb →+* O, V.v (τ f) < 1 →
      IsDistinguished V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G)) ∧
      untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G))
          (WittVector.map τ z - WittVector.teichmuller p (τ c)) ≤
        untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G))
            (p : WittVector p O) *
          max (V.v (τ c)) (V.v (τ f) ^ m)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j jτ : S →+* WittVector p O) (τ₀ : Fin n → O) (τ : S →+* O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) → IsTiltPoint V C τ → IsTeichmullerLift C τ jτ →
    (Corresponds V C j τ ↔ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jτ j ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jτ j ≤ V.v (boundaryMonomialAt C τ)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ σ : Fin n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
    (∀ i, j (C.coord i) - WittVector.teichmuller p (σ i) ∈ Ideal.span {j (C.definingEquation p)}) →
    ∃ τ : S →+* O, (∀ i, τ (C.coord i) = σ i) ∧ Corresponds V C j τ ∧
      ∀ jτ : S →+* WittVector p O, IsTeichmullerLift C τ jτ →
        Ideal.span {jτ (C.definingEquation p)} = Ideal.span {j (C.definingEquation p)} ∧ ∀ s, j s - jτ s ∈ Ideal.span {j (C.definingEquation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfUniformNear (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O) (τ τ' : S →+* O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀' → IsDistinguished V (j (C.definingEquation p)) → IsDistinguished V (j' (C.definingEquation p)) →
    Corresponds V C j τ → Corresponds V C j' τ' →
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) ↔ (TiltUniformlyNear V τ τ' ∧ tiltDist V C τ τ' < 1)) ∧
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1 →
      max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j') (V.v (boundaryMonomialAt C τ)) = max (tiltDist V C τ τ') (V.v (boundaryMonomialAt C τ)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
