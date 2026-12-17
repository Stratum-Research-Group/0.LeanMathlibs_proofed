import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.FieldTheory.PerfectClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

abbrev PerfectClosureMvPolynomial (p : ℕ) [Fact p.Prime] (N : ℕ) : Type :=
  PerfectClosure (MvPolynomial (Fin (N + 1)) (ZMod p)) p

noncomputable abbrev perfectClosureX (p : ℕ) [Fact p.Prime] (N : ℕ) (i : Fin (N + 1)) : PerfectClosureMvPolynomial p N :=
  PerfectClosure.of _ p (MvPolynomial.X i)

noncomputable abbrev teichmullerEvalHom (p : ℕ) [Fact p.Prime] (N : ℕ) :
    MvPolynomial (Fin N) ℤ →+* WittVector p (PerfectClosureMvPolynomial p N) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => WittVector.teichmuller p (perfectClosureX p N i.succ)

def HasThetaMapExtendingSeminorm (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (w : MvPolynomial (Fin N) ℤ → ℝ≥0), IsMulUltrametricSeminorm w → (∀ f, w f ≤ 1) → 0 < w (p : _) →
    w (p : _) < 1 →
    ∃ (Ω : Type) (_ : CommRing Ω) (nΩ : Ω → ℝ≥0) (θ : WittVector p (PerfectClosureMvPolynomial p N) →+* Ω),
      IsMulUltrametricSeminorm nΩ ∧ (∀ a, nΩ a ≤ 1) ∧
      θ ((p : WittVector p (PerfectClosureMvPolynomial p N)) - WittVector.teichmuller p (perfectClosureX p N 0)) = 0 ∧
      ∀ g, nΩ (θ (teichmullerEvalHom p N g)) = w g

def HasCompleteExtensionWithCompatibleRoots (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (w : MvPolynomial (Fin N) ℤ → ℝ≥0), IsMulUltrametricSeminorm w → (∀ f, w f ≤ 1) → 0 < w (p : _) →
    w (p : _) < 1 →
    ∃ (Ω : Type) (_ : CommRing Ω) (nΩ : Ω → ℝ≥0) (ι : MvPolynomial (Fin N) ℤ →+* Ω) (π : ℕ → Ω)
      (y : Fin N → ℕ → Ω),
      IsMulUltrametricSeminorm nΩ ∧ (∀ a, nΩ a ≤ 1) ∧ (∀ g, nΩ (ι g) = w g) ∧
      IsAdicComplete (Ideal.span {(p : Ω)}) Ω ∧
      π 0 = p ∧ (∀ k, π (k + 1) ^ p = π k) ∧ (∀ i, y i 0 = ι (MvPolynomial.X i)) ∧
      ∀ i k, y i (k + 1) ^ p = y i k

def HasFontaineTheta (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (Ω : Type) [CommRing Ω], IsAdicComplete (Ideal.span {(p : Ω)}) Ω →
    ∀ (π : ℕ → Ω) (y : Fin N → ℕ → Ω), (∀ k, π (k + 1) ^ p = π k) → (∀ i k, y i (k + 1) ^ p = y i k) →
    ∃ θ : WittVector p (PerfectClosureMvPolynomial p N) →+* Ω, θ (WittVector.teichmuller p (perfectClosureX p N 0)) = π 0 ∧
      ∀ i, θ (WittVector.teichmuller p (perfectClosureX p N i.succ)) = y i 0

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
