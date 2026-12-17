import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallJacobianProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def SameLeadingTerm (V : PerfectCompleteValuation p O) (ξ ξ' x x' : WittVector p O) : Prop :=
  ∃ b : O, b ≠ 0 ∧ untiltNorm V ξ (x - WittVector.teichmuller p b) < V.v b ∧
    untiltNorm V ξ' (x' - WittVector.teichmuller p b) < V.v b

def OpenBallIffSameLeadingTerms (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O),
    IsLift V C j τ₀ → IsLift V C j' τ₀' → IsNear V C j j' →
    (chartDistance V C j j' < 1 ↔ ∀ i ∈ C.xs, SameLeadingTerm V (j (C.definingEquation p)) (j' (C.definingEquation p)) (j (C.coord i)) (j' (C.coord i)))

def NormalizedBlowupChartLiftsToQuotient (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (π₀ : O)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})) (l : ℕ)
    (f : Fin (l + 1) → R) (a : O),
    V.v π₀ < 1 → a ≠ 0 → f 0 ≠ 0 →
    (∀ ε ψ (g : Fin (l + 1) → MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint V ε ψ →
      (∀ i, Ideal.Quotient.mk _ (g i) = ι (f i)) →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (g 0)) = V.v a ∧ ∀ i, untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (g i)) ≤ V.v a) →
    ∃ κ : ↥(integralClosure ↥(Algebra.adjoin R (Set.range fun i =>
          algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)) →+*
        (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}),
      ∀ (r : R) (hr : algebraMap R (FractionRing R) r ∈ integralClosure ↥(Algebra.adjoin R (Set.range fun i =>
          algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)),
        κ ⟨_, hr⟩ = ι r

def ChartMapFactorsThroughSubst (V : PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] : Prop :=
  ∀ (C' : StrictLogChart p n' S') (j' : S' →+* WittVector p O) (τ' : Fin n' → O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (π₀ : O) (ρ : Fin n → O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})),
    V.v π₀ < 1 → IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' →
    Ideal.span {j' (C'.definingEquation p)} = Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)} →
    σ (C'.definingEquation p) = 0 →
    (∀ (s : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s →
      MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)}) →
    (∀ i ∈ C'.xs, ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin n) (WittVector p O)),
      IsOpenUnitBallPoint V ε ψ → Ideal.Quotient.mk _ g = σ (C'.coord i) →
      untiltNorm V (ψ (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i)) →
    ∃ Θ : Fin n' → MvPowerSeries (Fin n) (WittVector p O), (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) ∧
      ∀ s, Ideal.Quotient.mk _ (MvPowerSeries.subst Θ (J' s)) = σ s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
