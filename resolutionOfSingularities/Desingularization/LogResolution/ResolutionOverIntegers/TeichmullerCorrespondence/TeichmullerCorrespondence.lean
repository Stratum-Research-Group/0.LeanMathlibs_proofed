import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def tiltUniformizer (C : LogChart n S) (τ : S →+* O) : O := ∏ i, τ (C.coord i) ^ C.α i

def IsTiltPoint (V : PerfectCompleteValuation p O) (C : LogChart n S) (τ : S →+* O) : Prop :=
  tiltUniformizer C τ ≠ 0 ∧ V.v (tiltUniformizer C τ) < 1

def Corresponds (V : PerfectCompleteValuation p O) (C : LogChart n S) (j : S →+* WittVector p O) (τ : S →+* O) : Prop :=
  IsTiltPoint V C τ ∧
  (∀ i ∈ C.xs, untiltNorm V (j (C.equation p))
      (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤ V.v (tiltUniformizer C τ) * V.v (τ (C.coord i))) ∧
  ∀ s, j s - WittVector.teichmuller p (τ s) ∈
    Ideal.span ({WittVector.teichmuller p (tiltUniformizer C τ), j (C.equation p)} : Set (WittVector p O))

def HasTeichmullerApproximation (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (Bb : Type u) [CommRing Bb] [CharP Bb p] [PerfectRing Bb p] (f : Bb) (G z : WittVector p Bb) (m : ℕ),
    ∃ c : Bb, ∀ τ : Bb →+* O, V.v (τ f) < 1 →
      IsDistinguished V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G)) ∧
      untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G))
          (WittVector.map τ z - WittVector.teichmuller p (τ c)) ≤
        untiltNorm V (WittVector.map τ ((p : WittVector p Bb) - WittVector.teichmuller p f * G))
            (p : WittVector p O) *
          max (V.v (τ c)) (V.v (τ f) ^ m)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
