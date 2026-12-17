import Mathlib

noncomputable section

namespace LargeCharacteristic

def gaugeL : ℝ := 100

def gaugeC0 : ℝ := 1000

def gaugeDelta : ℝ := 1 / 10000

def gaugeKappa (n : ℕ) : ℝ := 1 / 2 * (1 / 6) ^ (n - 1)

theorem gaugeKappa_one : gaugeKappa 1 = 1 / 2 := by
  simp [gaugeKappa]

theorem gaugeKappa_succ {n : ℕ} (hn : 1 ≤ n) : gaugeKappa (n + 1) = gaugeKappa n / 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [gaugeKappa, Nat.add_sub_cancel_left, show 1 + m + 1 - 1 = m + 1 by omega, pow_succ]
  ring

theorem gaugeKappa_pos (n : ℕ) : 0 < gaugeKappa n := by
  unfold gaugeKappa
  positivity

def gaugeLn (n : ℕ) : ℝ := gaugeL * (2 * gaugeL) ^ (n ^ 2)

def gaugeBstar (n : ℕ) (ρ : ℝ) : ℝ := 2 * n * (2 * gaugeC0 + 3) * ρ / gaugeKappa (n - 1)

def gaugeM (n : ℕ) (ρ : ℝ) : ℝ := 10 ^ 5 * n * gaugeLn n * gaugeBstar n ρ

def ConditionG : (n : ℕ) → (Fin n → ℝ) → ℕ → Prop
  | 0, _, _ => True
  | 1, _, _ => True
  | n + 2, c, p =>
      ConditionG (n + 1) (Fin.tail c) p ∧
        8 * ((n + 2 : ℕ) : ℝ) * gaugeM (n + 2) (c 1 / c (Fin.last (n + 1))) ≤ c 0 / c 1 ∧
        gaugeBstar (n + 2) (c 1 / c (Fin.last (n + 1))) ≤ p

theorem conditionG_zero (c : Fin 0 → ℝ) (p : ℕ) : ConditionG 0 c p := trivial

theorem conditionG_one (c : Fin 1 → ℝ) (p : ℕ) : ConditionG 1 c p := trivial

theorem conditionG_add_two (n : ℕ) (c : Fin (n + 2) → ℝ) (p : ℕ) :
    ConditionG (n + 2) c p ↔
      ConditionG (n + 1) (Fin.tail c) p ∧
        8 * ((n + 2 : ℕ) : ℝ) * gaugeM (n + 2) (c 1 / c (Fin.last (n + 1))) ≤ c 0 / c 1 ∧
        gaugeBstar (n + 2) (c 1 / c (Fin.last (n + 1))) ≤ p :=
  Iff.rfl

structure Gauge (N : ℕ) where

  c : Fin N → ℝ
  strictAnti : StrictAnti c
  pos : ∀ j, 0 < c j
  linearIndependent : LinearIndependent ℚ c

namespace Gauge

variable {N : ℕ} (g : Gauge N)

def psi {σ : Type*} [Fintype σ] (w : σ → ℝ) : ℝ :=
  ⨆ ι : σ ↪ Fin N, ∑ s, g.c (ι s) * w s

theorem sum_le_psi {σ : Type*} [Fintype σ] (w : σ → ℝ) (ι : σ ↪ Fin N) :
    ∑ s, g.c (ι s) * w s ≤ g.psi w :=
  le_ciSup (f := fun ι : σ ↪ Fin N => ∑ s, g.c (ι s) * w s) (Set.finite_range _).bddAbove ι

@[simp]
theorem psi_zero {σ : Type*} [Fintype σ] : g.psi (0 : σ → ℝ) = 0 := by
  simp [psi, Real.iSup_const_zero]

theorem psi_nonneg {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) : 0 ≤ g.psi w :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun s _ => mul_nonneg (g.pos _).le (hw s)

def first [NeZero N] : ℝ := g.c 0

def last [NeZero N] : ℝ := g.c ⟨N - 1, Nat.sub_lt (NeZero.pos N) one_pos⟩

def Good [NeZero N] (p : ℕ) : Prop :=
  ConditionG N g.c p ∧ 20 * g.first / (gaugeKappa N * g.last) ≤ p

end Gauge

def gaugeOne : Gauge 1 where
  c := fun _ => 1
  strictAnti := fun a b h => absurd (Subsingleton.elim a b) h.ne
  pos := fun _ => one_pos
  linearIndependent := by
    rw [linearIndependent_unique_iff]
    exact one_ne_zero

theorem gaugeOne_good {p : ℕ} (hp : 40 ≤ p) : gaugeOne.Good p := by
  refine ⟨trivial, ?_⟩
  simp only [Gauge.first, Gauge.last, gaugeOne, gaugeKappa_one]
  norm_num
  exact_mod_cast hp

end LargeCharacteristic

end
