import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : ℕ) where
  𝒜 : (Fin J → ℤ) → AddSubgroup S
  graded : ∀ M : ℕ, GradedRing (fun l => (𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom)
  closed : ∀ (l : Fin J → ℤ) (s : S), (∀ M : ℕ, ∃ s' ∈ 𝒜 l, s - s' ∈ C.completionIdeal ^ M) → s ∈ 𝒜 l
  wt : Fin n → Fin J → ℤ
  ht : ∀ i, C.coord i ∈ 𝒜 (wt i)
  equation_mem_zero : C.definingEquation p ∈ 𝒜 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusTwistLiftOfGradedChart (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : ℕ) (𝒢 : GradedChart C J)
    (c : Fin J → (WittVector p O)ˣ) (j : S →+* WittVector p O) (τ₀ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ →
      ∃ jc : S →+* WittVector p O,
        (∀ (u : Fin J → ℤ) (s : S), s ∈ 𝒢.𝒜 u → jc s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j s) ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jc τ₀ ∧ jc (C.definingEquation p) = j (C.definingEquation p) ∧
        (∀ (j' jc' : S →+* WittVector p O) (τ₀' : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀' →
          (∀ (u : Fin J → ℤ) (s : S), s ∈ 𝒢.𝒜 u → jc' s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j' s) →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jc jc' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ∧ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jc jc')) ∧
        ((∀ k, V.v (WittVector.constantCoeff ((c k : WittVector p O) - 1)) < 1) →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j jc ∧
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j jc = Finset.univ.sup fun i =>
            untiltNorm V (j (C.definingEquation p)) (((∏ k, c k ^ 𝒢.wt i k : (WittVector p O)ˣ) : WittVector p O) - 1) *
              untiltNorm V (j (C.definingEquation p)) (j (C.coord i)) / untiltNorm V (j (C.definingEquation p)) (j (C.logFactor i)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
