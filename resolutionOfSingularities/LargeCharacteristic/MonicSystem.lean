import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.Gauge

noncomputable section

namespace LargeCharacteristic

open Polynomial
open scoped ENNReal

structure MonicSystem (V : Type*) [CommRing V] (ι : Type*) where

  deg : ℕ

  f : ι → V[X]
  monic : ∀ i, (f i).Monic
  natDegree_eq : ∀ i, (f i).natDegree = deg
  deg_pos : 0 < deg

namespace MonicSystem

variable {σ k ι : Type*} [Fintype σ] [Field k]

def pow (V ι : Type*) [CommRing V] [Nontrivial V] (μ : ℕ) (hμ : 0 < μ) : MonicSystem V ι where
  deg := μ
  f := fun _ => X ^ μ
  monic := fun _ => monic_X_pow μ
  natDegree_eq := fun _ => natDegree_X_pow μ
  deg_pos := hμ

variable (F : MonicSystem (MvPowerSeries σ k) ι)

def Admissible (c : ι → MvPowerSeries σ k) (C : Centre σ k) : Prop :=
  (∀ s, C.w s ≤ 1) ∧
    ∀ i, ∀ l : ℕ, 1 ≤ l → l ≤ F.deg → (taylor (c i) (F.f i)).coeff (F.deg - l) ∈ C.ideal l

def inv {N : ℕ} (g : Gauge N) : ℝ≥0∞ :=
  ⨅ (c : ι → MvPowerSeries σ k) (C : Centre σ k) (_ : F.Admissible c C), ENNReal.ofReal (g.psi C.w)

theorem inv_le {N : ℕ} (g : Gauge N) {c : ι → MvPowerSeries σ k} {C : Centre σ k}
    (h : F.Admissible c C) : F.inv g ≤ ENNReal.ofReal (g.psi C.w) :=
  iInf₂_le_of_le c C (iInf_le_of_le h le_rfl)

theorem inv_eq_top_of_forall {N : ℕ} (g : Gauge N)
    (h : ∀ (c : ι → MvPowerSeries σ k) (C : Centre σ k), ¬ F.Admissible c C) : F.inv g = ⊤ := by
  simp [inv, h]

def PairEquiv (c : ι → MvPowerSeries σ k) (C : Centre σ k) (c' : ι → MvPowerSeries σ k)
    (C' : Centre σ k) : Prop :=
  C.Equiv C' ∧ ∀ i, c i - c' i ∈ C.ideal 1

theorem PairEquiv.refl (c : ι → MvPowerSeries σ k) (C : Centre σ k) : PairEquiv c C c C :=
  ⟨Centre.Equiv.refl C, fun i => by simp⟩

theorem PairEquiv.symm {c c' : ι → MvPowerSeries σ k} {C C' : Centre σ k}
    (h : PairEquiv c C c' C') : PairEquiv c' C' c C :=
  ⟨h.1.symm, fun i => by
    rw [← h.1 1, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (h.2 i)⟩

theorem PairEquiv.trans {c c' c'' : ι → MvPowerSeries σ k} {C C' C'' : Centre σ k}
    (h : PairEquiv c C c' C') (h' : PairEquiv c' C' c'' C'') : PairEquiv c C c'' C'' :=
  ⟨h.1.trans h'.1, fun i => by
    rw [← sub_add_sub_cancel (c i) (c' i) (c'' i)]
    exact Ideal.add_mem _ (h.2 i) (by rw [h.1 1]; exact h'.2 i)⟩

def IsOptimal {N : ℕ} (g : Gauge N) (c : ι → MvPowerSeries σ k) (C : Centre σ k) : Prop :=
  F.Admissible c C ∧ ENNReal.ofReal (g.psi C.w) = F.inv g

theorem IsOptimal.inv_ne_top {N : ℕ} {g : Gauge N} {c : ι → MvPowerSeries σ k} {C : Centre σ k}
    (h : F.IsOptimal g c C) : F.inv g ≠ ⊤ := by
  rw [← h.2]
  exact ENNReal.ofReal_ne_top

theorem pow_admissible [Finite σ] (μ : ℕ) (hμ : 0 < μ) :
    (pow (MvPowerSeries σ k) ι μ hμ).Admissible 0
      (Centre.standard (k := k) 0 fun _ => le_rfl) := by
  refine ⟨fun _ => zero_le_one, fun i l hl hlμ => ?_⟩
  have hne : μ - l ≠ μ := by omega
  simp [pow, Centre.standard, coeff_X_pow, hne]

theorem inv_pow [Finite σ] {N : ℕ} (g : Gauge N) (μ : ℕ) (hμ : 0 < μ) :
    (pow (MvPowerSeries σ k) ι μ hμ).inv g = 0 := by
  refine le_antisymm ?_ bot_le
  refine ((pow (MvPowerSeries σ k) ι μ hμ).inv_le g (pow_admissible μ hμ)).trans ?_
  simp [Centre.standard]

end MonicSystem

end LargeCharacteristic

end
