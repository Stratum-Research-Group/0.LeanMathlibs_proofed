import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.ReductionLemma
import LargeCharacteristic.Invariant.SpecialisationParameters
import LargeCharacteristic.Invariant.SpecialisationAssembly

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

def IsCompletionAtPrime {V V₂ : Type*} [CommRing V] [CommRing V₂] (m₂ : Ideal V₂) (q : Ideal V)
    (θ : V →+* V₂) : Prop :=
  m₂.comap θ = q ∧ ∀ n : ℕ,
    (∀ y : V₂, ∃ a s : V, s ∉ q ∧ θ s * y - θ a ∈ m₂ ^ n) ∧
      ∀ a : V, (θ a ∈ m₂ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n)

variable {p N : ℕ} [Fact p.Prime] {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ] [Field k]
  [CharP k p] [Field κ] [CharP κ p] (F : MonicSystem (MvPowerSeries σ k) ι)

theorem sc1_inv_le [NeZero N] [Finite ι] (g : Gauge N) (hg : g.Good p)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) :
    F.inv g ≤ (F.map θ).inv g :=
  specAsm_inv_le F g hg hσ q hq θ hθ

theorem sc1_of_inv_eq [NeZero N] [Finite ι] (g : Gauge N) (hg : g.Good p)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (hopt : F.IsOptimal g c v) (heq : (F.map θ).inv g = F.inv g) :
    v.plusIdeal ≤ q ∧ ∃ v₂ : Centre τ κ, (F.map θ).IsOptimal g (fun i => θ (c i)) v₂ ∧
      ∀ a, v₂.ideal a = (v.ideal a).map θ := by
  have hplus := specAsm_plusIdeal_le F g hg hσ q hq θ hθ hopt heq
  obtain ⟨v₂, had, hpsi, hI⟩ := specParams_converse F g hσ q hq θ hθ hopt.1 hplus
  exact ⟨hplus, v₂, ⟨had, by rw [hpsi, hopt.2, heq]⟩, hI⟩

theorem sc1_admissible_of_plusIdeal_le [NeZero N] (g : Gauge N) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (hadm : F.Admissible c v) (hq' : v.plusIdeal ≤ q) :
    ∃ v₂ : Centre τ κ, (F.map θ).Admissible (fun i => θ (c i)) v₂ ∧ g.psi v₂.w = g.psi v.w ∧
      ∀ a, v₂.ideal a = (v.ideal a).map θ :=
  specParams_converse F g hσ q hq θ hθ hadm hq'

end MonicSystem

end LargeCharacteristic

end
