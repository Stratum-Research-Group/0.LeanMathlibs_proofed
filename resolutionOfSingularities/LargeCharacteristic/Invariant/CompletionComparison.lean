import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.TayMap
import LargeCharacteristic.Invariant.Specialization
import LargeCharacteristic.Invariant.Genericity

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries σ k) ι)

theorem exists_not_mem_of_invAtPrime_lt [NeZero N] [Finite ι] {R β : Type*} [CommRing R]
    [IsNoetherianRing R] [CharP R p] {b : β → R} (hb : IsPBasis p b) (Z : Set β) (hZ : Z.Finite)
    (y : Ideal R) [y.IsPrime] (hy : y = Ideal.span (b '' Z))
    (hC : IsPBasis p fun i : (Zᶜ : Set β) => Ideal.Quotient.mk y (b i))
    (E : MonicSystem R ι) (g : Gauge N) (hg : g.Good p) (hinv : invAtPrime p b y E g ≠ ⊤) :
    ∃ a : R, a ∉ y ∧ ∀ (x : Ideal R) (_ : x.IsPrime), y ≤ x →
      ringKrullDim (Localization.AtPrime x) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) →
      invAtPrime p b x E g < invAtPrime p b y E g → a ∈ x :=
  gen_exists_not_mem hb Z hZ y hy hC E g hg hinv

variable [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
include hg hσ

section Completion

variable {τ : Type*} {κ : Type u} [Fintype τ] [Field κ] [CharP κ p]

theorem inv_le_inv_map_completion (hσ₁ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k))
    [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) : F.inv g ≤ (F.map θ).inv g :=
  F.sc1_inv_le g hg hσ₁ q hq θ hθ

theorem IsOptimal.inv_map_completion_eq_iff (hσ₁ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (hopt : F.IsOptimal g c v) :
    ((F.map θ).inv g = F.inv g ↔ v.plusIdeal ≤ q) ∧
      (v.plusIdeal ≤ q → ∃ v₂ : Centre τ κ, (F.map θ).IsOptimal g (fun i => θ (c i)) v₂ ∧
        ∀ a, v₂.ideal a = (v.ideal a).map θ) := by
  have hle := F.inv_le_inv_map_completion g hg hσ hσ₁ q hq θ hθ
  have hq₂ : v.plusIdeal ≤ q → (F.map θ).inv g = F.inv g := fun hq' => by
    obtain ⟨v₂, had, hpsi, -⟩ := F.sc1_admissible_of_plusIdeal_le g hσ₁ q hq θ hθ hopt.1 hq'
    refine le_antisymm ?_ hle
    calc (F.map θ).inv g ≤ ENNReal.ofReal (g.psi v₂.w) := (F.map θ).inv_le g had
      _ = F.inv g := by rw [hpsi, hopt.2]
  refine ⟨⟨fun heq => (F.sc1_of_inv_eq g hg hσ₁ q hq θ hθ hopt heq).1, hq₂⟩, fun hq' => ?_⟩
  exact (F.sc1_of_inv_eq g hg hσ₁ q hq θ hθ hopt (hq₂ hq')).2

end Completion

end MonicSystem

end LargeCharacteristic

end
