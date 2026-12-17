import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Algebra.Polynomial.Eval.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure LogChart (n : ℕ) (S : Type w) [CommRing S] where
  xs : Finset (Fin n)
  τ : MvPolynomial (Fin n) ℤ →+* S
  etale : τ.FormallyEtale
  eft : τ.EssFiniteType
  α : Fin n → ℕ
  α_pos : ∀ i ∈ xs, 1 ≤ α i
  α_zero : ∀ i ∉ xs, α i = 0
  g : S

namespace LogChart

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def coord (C : LogChart n S) (i : Fin n) : S := C.τ (MvPolynomial.X i)

noncomputable def logCoordOrOne (C : LogChart n S) (i : Fin n) : S := if i ∈ C.xs then C.coord i else 1

noncomputable def equation (p : ℕ) (C : LogChart n S) : S := (p : S) - (∏ i, C.coord i ^ C.α i) * C.g

end LogChart

variable {n : ℕ} {S : Type w} [CommRing S]

def IsPointLift (V : PerfectCompleteValuation p O) (C : LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O) : Prop :=
  (∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
    j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w) ∧
  (∏ i, τ₀ i ^ C.α i) ≠ 0 ∧ V.v (∏ i, τ₀ i ^ C.α i) < 1

def IsPowerSeriesExtension (C : LogChart n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) : Prop :=
  (∀ s, MvPowerSeries.constantCoeff (J s) = j s) ∧
  ∀ i, J (C.coord i) = algebraMap (WittVector p O) _ (j (C.coord i)) +
    algebraMap (WittVector p O) _ (j (C.logCoordOrOne i)) * MvPowerSeries.X i

noncomputable def chartDist (V : PerfectCompleteValuation p O) (C : LogChart n S) (j j' : S →+* WittVector p O) : ℝ≥0 :=
  Finset.univ.sup fun i =>
    untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) / untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i))

def HasSameCenter (V : PerfectCompleteValuation p O) (j j' : S →+* WittVector p O) : Prop :=
  ∀ s, V.v (WittVector.constantCoeff (j' s - j s)) < 1

def MonicPolynomialsHaveRoots (_V : PerfectCompleteValuation p O) : Prop :=
  ∀ f : Polynomial O, f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0

def SharpSurjective (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ : WittVector p O, IsDistinguished V ξ → ∀ x : WittVector p O, ∃ c : O,
    x - WittVector.teichmuller p c ∈ Ideal.span {ξ}

def SharpSurjectiveOfAlgClosed (V : PerfectCompleteValuation p O) : Prop := MonicPolynomialsHaveRoots V → SharpSurjective V

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
