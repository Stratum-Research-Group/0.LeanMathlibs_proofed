import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Data.NNReal.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

structure PerfectCompleteValuation (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    where
  v : Valuation O ℝ≥0
  le_one : ∀ x, v x ≤ 1
  eq_zero : ∀ x, v x = 0 → x = 0
  dvd_of_le : ∀ x y, v x ≤ v y → y ∣ x
  exists_val : ∀ r : ℝ≥0, 0 < r → r ≤ 1 → ∃ a, v a = r
  res_infinite : ∀ s : Finset O, ∃ w, ∀ x ∈ s, v (w - x) = 1
  complete : ∀ ϖ : O, ϖ ≠ 0 → v ϖ < 1 → IsAdicComplete (Ideal.span {ϖ}) O

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsDistinguished (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : Prop :=
  ∃ (a : O) (w : WittVector p O), V.v a < 1 ∧ IsUnit w ∧
    ξ = WittVector.teichmuller p a + (p : WittVector p O) * w

noncomputable def untiltNorm (V : PerfectCompleteValuation p O) (ξ x : WittVector p O) : ℝ≥0 :=
  sInf ((fun c => V.v c) '' {c : O | x ∈ Ideal.span
    ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))})

noncomputable def distinguishedPowerSeries {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  algebraMap (WittVector p O) _ (p : WittVector p O) -
    algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * h

def IsOpenUnitBallPoint (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : Prop :=
  (∀ i, V.v (ε i) < 1) ∧ ∀ i, ψ (MvPowerSeries.X i) = WittVector.teichmuller p (ε i)

noncomputable def ballRadius (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) : ℝ≥0 :=
  Finset.univ.sup fun i => V.v (ε i)

noncomputable def rescaleByTeichmuller {n : ℕ} (ρ : O) :
    MvPowerSeries (Fin n) (WittVector p O) →+* MvPowerSeries (Fin n) (WittVector p O) :=
  MvPowerSeries.rescale (fun _ => WittVector.teichmuller p ρ)

noncomputable def linearPartNorm (V : PerfectCompleteValuation p O) {n : ℕ} (ξ₀ : WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) : ℝ≥0 :=
  Finset.univ.sup fun i => untiltNorm V ξ₀ (MvPowerSeries.coeff (Finsupp.single i 1) f)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
