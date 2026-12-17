import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.PerfectClosure
open NNReal

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

structure FrobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop where
  noeth : IsNoetherianRing Λ
  maxl : IsLocalRing.maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t))
  dim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)
  complete : IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ
  red_surj : Function.Surjective red
  red_ker : RingHom.ker red = IsLocalRing.maximalIdeal Λ
  pbasis : IsPBasis p (fun i => red (s i))
  frob_s : ∀ i, φ (s i) = s i ^ p
  frob_t : ∀ i, φ (t i) = t i ^ p
  frob_lift : ∀ x, (p : Λ) ∣ φ x - x ^ p

def BoundedSeminormsArePullbacks {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  ∀ (N : ℕ) (w : MvPolynomial (Fin N) (PerfectClosure κ p) → ℝ≥0), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w → (∀ g, w g ≤ 1) →
    ∃ f : MvPolynomial (Fin N) (PerfectClosure κ p) →+* O, ∀ g, w g = V.v (f g)

def ExistsFrobeniusLiftBaseCohenRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (e : ℕ) (sb : Fin e → κ), IsPBasis p sb →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCohenRing p κ O →
      ∃ (red : O →+* κ) (s : Fin e → O) (φ : O →+* O), (∀ i, red (s i) = sb i) ∧
        FrobeniusLiftBase O p κ red s (Fin.elim0 : Fin 0 → O) φ

def ExistsFrobeniusLiftBasePowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (e : ℕ) (sb : Fin e → κ), IsPBasis p sb →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCohenRing p κ O → ∀ (m : ℕ),
      ∃ (_ : IsLocalRing (MvPowerSeries (Fin m) O)) (red : MvPowerSeries (Fin m) O →+* κ)
        (s : Fin e → MvPowerSeries (Fin m) O) (φ : MvPowerSeries (Fin m) O →+* MvPowerSeries (Fin m) O),
        (∀ i, red (s i) = sb i) ∧ FrobeniusLiftBase (MvPowerSeries (Fin m) O) p κ red s (fun i => MvPowerSeries.X i) φ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
