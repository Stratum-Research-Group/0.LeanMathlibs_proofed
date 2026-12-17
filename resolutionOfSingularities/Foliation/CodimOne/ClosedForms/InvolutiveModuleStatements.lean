import Mathlib
import Foliation.CodimOne.ClosedForms.NormalFormStatements
import Foliation.CodimOne.ClosedForms.StraighteningStatements
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

noncomputable section

section TT

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def IsBasisOfDerivationSubmodule (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))
    {ι : Type*} [Fintype ι] (b : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  (∀ j, b j ∈ TT) ∧ ∀ D ∈ TT, ∃! c : ι → MvPowerSeries σ K, D = ∑ j, c j • b j

def IsFreeInvolutiveLogModule (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ) : Prop :=
  TT ≤ coeffFieldLogDerivations K B ∧ (∃ b : Fin ρ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), IsBasisOfDerivationSubmodule K TT b) ∧
    ∀ D ∈ TT, ∀ E ∈ TT, ⁅D, E⁆ ∈ TT

def IsTorusDataOfModule (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) {q : ℕ}
    (S : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (z : σ → MvPowerSeries σ K)
    (Z : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w : Fin q → σ → K) : Prop :=
  (∀ i j, ⁅S i, S j⁆ = 0) ∧ LinearIndependent K w ∧ IsFormalCoordinateSystem z ∧
  (∀ j i, S j (z i) = algebraMap K (MvPowerSeries σ K) (w j i) * z i) ∧
  (∀ b ∈ B, ∃ e : MvPowerSeries σ K, IsUnit e ∧ z b = e * X b) ∧
  IsBasisOfDerivationSubmodule K TT Z ∧
  (∀ i j, ⁅S i, Z j⁆ = 0) ∧ (∀ i, ∀ D ∈ TT, ⁅S i, D⁆ ∈ TT) ∧
  (∀ i j, ⁅S i, Z j - S j⁆ = 0) ∧ (∀ j, IsNilpotent (linearPartMatrix K (Z j - S j))) ∧
  (∀ i j, Commute (linearPartMatrix K (Z i - S i)) (linearPartMatrix K (Z j - S j))) ∧ (∀ j, IsSemisimplePartDerivation K (Z j) (S j))

end TT

def TransverseElementIsParameterOfModule : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ),
    IsFreeInvolutiveLogModule K B TT ρ →
    ∀ D ∈ TT, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), ∀ e : (MvPowerSeries σ K)ˣ, D w = e →
      w ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 ⊔
        Ideal.span (Set.range fun b : B => (X (b : σ) : MvPowerSeries σ K)) ∧
      ((e⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) • D ∈ TT ∧
      (((e⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) • D) w = 1

def TaylorProjectionPropertiesLog : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ),
    ∀ D ∈ coeffFieldLogDerivations K B, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D w = 1 →
      (∃ φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K, ⇑φ = taylorProjection K D w) ∧
      (∀ f, D (taylorProjection K D w f) = 0) ∧
      (∀ f, D f = 0 → taylorProjection K D w f = f) ∧
      (∀ f, taylorProjection K D w f = 0 ↔ f ∈ Ideal.span {w}) ∧
      ∀ (f : MvPowerSeries σ K) (N : ℕ),
        f - ∑ j ∈ Finset.range N, taylorProjection K D w ((⇑D)^[j] f) * w ^ j *
          algebraMap K (MvPowerSeries σ K) ((j.factorial : K))⁻¹ ∈ Ideal.span {w} ^ N

def StraightenModuleAlongTransverse : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ),
    IsFreeInvolutiveLogModule K B TT ρ →
    ∀ D ∈ TT, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D w = 1 →
      ∃ (c : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 1) K)
        (TT1 : Submodule (MvPowerSeries (B ⊕ Fin c) K)
          (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K))),

        Ψ w = X (Sum.inr 0) ∧
        (∀ b : B, Ψ (taylorProjection K D w (X (b : σ))) = X (Sum.inl (Sum.inl b)) ∧
          ∃ e : MvPowerSeries σ K, IsUnit e ∧ taylorProjection K D w (X (b : σ)) = e * X (b : σ)) ∧
        (∃ v : Fin c → MvPowerSeries σ K, ∀ t, Ψ (taylorProjection K D w (v t)) = X (Sum.inl (Sum.inr t))) ∧
        (∀ f, D f = 0 ↔ ∃ g, f = straighteningInclusion Ψ g) ∧
        (∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f)) ∧

        IsFreeInvolutiveLogModule K (standardBoundary B c) TT1 (ρ - 1) ∧
        (∀ Y1 ∈ TT1, ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT) ∧
        (∀ Y ∈ TT, Y w = 0 → ⁅D, Y⁆ = 0 → ∃ Y1 ∈ TT1, IsCoeffwiseExtension Ψ Y1 Y) ∧
        {Y | Y ∈ TT ∧ Y w = 0} =
          (Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ TT1, IsCoeffwiseExtension Ψ Y1 Y} : Set _) ∧
        TT = Submodule.span (MvPowerSeries σ K) (insert D {Y | ∃ Y1 ∈ TT1, IsCoeffwiseExtension Ψ Y1 Y})

def StraighteningOfModuleExists : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (ρ : ℕ),
    IsFreeInvolutiveLogModule K B TT ρ →
    ∃ (c a : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
      (TT' : Submodule (MvPowerSeries (B ⊕ Fin c) K)
        (Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K))),
      a ≤ ρ ∧
      (∀ b : B, ∃ e : MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K,
        IsUnit e ∧ Ψ (X (b : σ)) = e * X (Sum.inl (Sum.inl b))) ∧
      IsFreeInvolutiveLogModule K (standardBoundary B c) TT' (ρ - a) ∧
      (∀ Y ∈ TT', ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (B ⊕ Fin c) K)) ∧
      ∃ Ds : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        (∀ t f, Ψ (Ds t f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) ∧ (∀ t, Ds t ∈ TT) ∧
        (∀ Y1 ∈ TT', ∀ Y, IsCoeffwiseExtension Ψ Y1 Y → Y ∈ TT) ∧
        {Y | Y ∈ TT ∧ ∀ t, Y (adjoinedVariable Ψ t) = 0} =
          (Submodule.span (MvPowerSeries σ K) {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y} : Set _) ∧
        TT = Submodule.span (MvPowerSeries σ K) (Set.range Ds ∪ {Y | ∃ Y1 ∈ TT', IsCoeffwiseExtension Ψ Y1 Y})

def ExistsTorusDataOfModule : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (q : ℕ),
    IsFreeInvolutiveLogModule K B TT q → (∀ Y ∈ TT, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) →
    ∀ b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), IsBasisOfDerivationSubmodule K TT b →
      LinearIndependent K (fun j => linearPartMatrix K (b j)) →
      (∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j))) →
      (∃ Ss : Fin q → Matrix σ σ K, (∀ j, IsSemisimplePartMatrix K (linearPartMatrix K (b j)) (Ss j)) ∧ LinearIndependent K Ss) →
      ∃ S z Z w, IsTorusDataOfModule K B TT S z Z w ∧
        (∃ cm : Fin q → Fin q → MvPowerSeries σ K,
          (∀ j k, cm j k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) ∧ ∀ j, Z j = b j + ∑ k, cm j k • b k) ∧
        ∀ d : ℕ, ∃ L : ℕ, ∀ js : Fin L → Fin q,
          ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ d,
            (List.ofFn fun l => (Z (js l) - S (js l)).toLinearMap).prod f ∈
              IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (d + 1)

def ClosedStableSubspacesTorusStableOfModule : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) (q : ℕ)
    (S : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (z : σ → MvPowerSeries σ K)
    (Z : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w : Fin q → σ → K),
    IsFreeInvolutiveLogModule K B TT q → (∀ Y ∈ TT, ∀ f, Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) →
    IsTorusDataOfModule K B TT S z Z w →
    (∀ W : Submodule K (MvPowerSeries σ K), IsAdicClosed K σ W → (∀ D ∈ TT, ∀ f ∈ W, D f ∈ W) →
      ∀ j, ∀ f ∈ W, S j f ∈ W) ∧
    (∀ f : MvPowerSeries σ K, Prime f → (∀ D ∈ TT, D f ∈ Ideal.span {f}) → ∀ j, S j f ∈ Ideal.span {f}) ∧
    ∀ (ι : Type w) [Fintype ι] (W : Submodule K (ι → MvPowerSeries σ K)), IsAdicClosed K σ W →
      (∀ D ∈ TT, ∀ g ∈ W, (fun k => D (g k)) ∈ W) → ∀ j, ∀ g ∈ W, (fun k => S j (g k)) ∈ W

end

end Foliation.CodimOne.ClosedForms
