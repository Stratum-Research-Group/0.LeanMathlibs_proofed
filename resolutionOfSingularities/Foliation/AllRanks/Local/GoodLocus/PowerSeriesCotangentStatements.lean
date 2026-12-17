import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.CodimOne.ClosedForms.InvolutiveModuleStatements

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts MvPowerSeries CodimOne.PowerSeries CodimOne.ClosedForms

def PowerSeriesSingularCotangentBases : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
    (∀ Y ∈ TT, ∀ f, Y f ∈ maximalIdeal (MvPowerSeries σ K)) →
    (∀ Y, IsSingularDerivationIn TT Y ↔ Y ∈ TT) ∧
    (∀ f, IsInvariantCotangentElt TT f ↔ f ∈ maximalIdeal (MvPowerSeries σ K)) ∧
    (∀ (q : ℕ) (b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), IsBasisOfDerivationSubmodule K TT b →
      IsSingularDerivationBasis TT b) ∧
    (∀ (c : ℕ) (e : Fin c ≃ σ), IsInvariantCotangentBasis TT (fun i => (X (e i) : MvPowerSeries σ K))) ∧
    (∀ Y ∈ TT, ∀ i, Y (X i) - ∑ l, C (linearPartMatrix K Y i l) * X l ∈ maximalIdeal (MvPowerSeries σ K) ^ 2)

def PowerSeriesStronglyGoodIffLinearParts : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
    (∀ Y ∈ TT, ∀ f, Y f ∈ maximalIdeal (MvPowerSeries σ K)) →
    ∀ (q : ℕ) (b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), IsBasisOfDerivationSubmodule K TT b →
      (IsStronglyGood TT ↔ ∀ cv : Fin q → K, cv ≠ 0 → ¬ IsNilpotent (∑ j, cv j • linearPartMatrix K (b j)))

def PowerSeriesExtensionPreservesStronglyGood : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))
    (c a q : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (TT' : Submodule (MvPowerSeries (B ⊕ Fin c) K)
      (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)))
    (Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
    IsFreeInvolutiveLogModule K (standardBoundary B c) TT' q →
    (∀ Y ∈ TT', ∀ f, Y f ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K)) →
    (∀ t f, Ψ (Ds t f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) → (∀ t, Ds t ∈ TT) →
    (∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT) →
    TT = Submodule.span (MvPowerSeries σ K) (Set.range Ds ∪ {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y}) →
    (∀ Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K), ∃ Y, IsCoeffwiseExtension Ψ Y1 Y) ∧
    (∀ (q' : ℕ) (b' : Fin q' → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K)),
      IsBasisOfDerivationSubmodule K TT' b' → ∀ Y : Fin q' → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        (∀ k, IsCoeffwiseExtension Ψ (b' k) (Y k)) → IsSingularDerivationBasis TT Y) ∧
    (∀ (c0 : ℕ) (e : Fin c0 ≃ B ⊕ Fin c), IsInvariantCotangentBasis TT (fun i => straighteningInclusion Ψ (X (e i)))) ∧
    (∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → ∀ i,
      Y (straighteningInclusion Ψ (X i)) - ∑ l, C (linearPartMatrix K Y1 i l) * straighteningInclusion Ψ (X l) ∈ maximalIdeal (MvPowerSeries σ K) ^ 2) ∧
    (IsStronglyGood TT ↔ IsStronglyGood TT')

def PowerSeriesStronglyGoodActionFaithfulAbelian : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
    (∀ D ∈ TT, ∀ E ∈ TT, ⁅D, E⁆ ∈ TT) → (∀ Y ∈ TT, ∀ f, Y f ∈ maximalIdeal (MvPowerSeries σ K)) → IsStronglyGood TT →
    ∀ (q : ℕ) (b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), IsBasisOfDerivationSubmodule K TT b →
      LinearIndependent K (fun j => linearPartMatrix K (b j)) ∧
      (∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j))) ∧
      ∃ Ss : Fin q → Matrix σ σ K, (∀ j, IsSemisimplePartMatrix K (linearPartMatrix K (b j)) (Ss j)) ∧ LinearIndependent K Ss

def PowerSeriesStronglyGoodCoefficientsNonneg : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ),
    IsFreeInvolutiveLogModule K B TT ρ → IsStronglyGood TT →
    ∀ δ : Fin ρ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), IsBasisOfDerivationSubmodule K TT δ →
    ∀ μ : AddValuation (FormalMeromorphic K σ) (WithTop ℤ),
      (∀ f : MvPowerSeries σ K, 0 ≤ μ (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f)) →
      (∀ f ∈ maximalIdeal (MvPowerSeries σ K), 0 < μ (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f)) →
      ∀ cc : Fin ρ → FormalMeromorphic K σ,
        (∀ f : MvPowerSeries σ K, μ (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f) ≤
          μ (∑ j, cc j * fractionRingDerivation (δ j) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f))) →
        ∀ j, 0 ≤ μ (cc j)

end Foliation.AllRanks.Local.GoodLocus
