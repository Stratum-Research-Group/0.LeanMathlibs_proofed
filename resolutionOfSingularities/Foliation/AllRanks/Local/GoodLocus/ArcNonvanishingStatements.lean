import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesCotangentStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms

noncomputable def curveIdeal (K : Type u) [Field K] (n : ℕ) : Ideal (MvPowerSeries (Option (Fin n)) K) :=
  Ideal.span (Set.range fun i : Fin n => (X (some i) : MvPowerSeries (Option (Fin n)) K))

def NoNilpotentNormalVanishingOnCurve : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (n ρ : ℕ)
    (TT : Submodule (MvPowerSeries (Option (Fin n)) K)
      (Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))),
    IsFreeInvolutiveLogModule K ∅ TT ρ → IsStronglyGood TT →
    ∀ δ : Fin ρ → Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K), IsBasisOfDerivationSubmodule K TT δ →
    (∀ j, δ j (X none) = 0) →
    ∀ (a : Fin ρ → MvPowerSeries (Option (Fin n)) K) (Lm : Matrix (Fin n) (Fin n) (MvPowerSeries (Option (Fin n)) K)),
      (∃ j, a j ∉ curveIdeal K n) →
      (∀ i, (∑ j, a j • δ j) (X (some i)) - ∑ l, Lm i l * X (some l) ∈ curveIdeal K n ^ 2) →
      (∀ i l, (Lm ^ n) i l ∈ curveIdeal K n) → False

def NoTriangularNormalVanishingOnCurve : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (n ρ : ℕ)
    (TT : Submodule (MvPowerSeries (Option (Fin n)) K)
      (Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))),
    IsFreeInvolutiveLogModule K ∅ TT ρ → IsStronglyGood TT →
    ∀ δ : Fin ρ → Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K), IsBasisOfDerivationSubmodule K TT δ →
    (∀ j, δ j (X none) = 0) →
    ∀ (a : Fin ρ → MvPowerSeries (Option (Fin n)) K) (Lm : Matrix (Fin n) (Fin n) (MvPowerSeries (Option (Fin n)) K)),
      (∃ j, a j ∉ curveIdeal K n) →
      (∀ i, (∑ j, a j • δ j) (X (some i)) - ∑ l, Lm i l * X (some l) ∈ curveIdeal K n ^ 2) →
      (∀ i l, l ≤ i → Lm i l ∈ curveIdeal K n) → False

end Foliation.AllRanks.Local.GoodLocus
