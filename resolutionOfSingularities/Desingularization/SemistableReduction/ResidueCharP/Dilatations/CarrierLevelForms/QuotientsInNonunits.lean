import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdjoinQuotientPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem div_pow_eq_pow_mul_div_pow {j : K} (hj0 : j ≠ 0) {a b c : ℕ} (h : a + b = c) (f : K) : f / j ^ a = j ^ b * (f / j ^ c) := by
  subst h; rw [pow_add]; field_simp

theorem div_pow_mem_nonunitsIn {ξ : Subalgebra vk.integer K} {f j : K} (hf : f ∈ nonunitsIn ξ) (hj : IsUnitIn ξ j) (n : ℕ) :
    f / j ^ n ∈ nonunitsIn ξ := by
  rw [div_eq_inv_mul, ← inv_pow]; exact mul_mem_nonunitsIn (pow_mem hj.2.2 n) hf

theorem div_mem_of_mem_span {O B : Subalgebra vk.integer K} (h : O ≤ B) (T : Set K) (u : K) (N : Submodule B K)
    (H : ∀ x ∈ T, x / u ∈ N) : ∀ x ∈ Submodule.span O T, x / u ∈ N := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact H x hx
  | zero => simp
  | add x y _ _ a b => rw [add_div]; exact add_mem a b
  | smul r x _ hx =>
    have := N.smul_mem ⟨r, h r.2⟩ hx
    convert this using 1
    change (r : K) * x / u = (r : K) * (x / u)
    ring

theorem div_mem_of_mem_adjoin_div_of_mem_nonunitsIn {O ξ B : Subalgebra vk.integer K} {I J : Submodule O K} {j : K} {s : ℕ}
    (hI : ∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonunitsIn ξ) (hJ : J ≤ 1) (hj : j ∈ J) (hjξ : IsUnitIn ξ j)
    (hs : ∀ n ≥ s, J ^ n * 1 ⊓ I ≤ J ^ (n - s) * I)
    (hO1B : Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B)
    (N : Submodule B K) (u : K) (hN : ∀ f ∈ I, f / j ^ s / u ∈ N) :
    ∀ z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)), z ∈ nonunitsIn ξ → z / u ∈ N := by
  intro z hz hzξ
  obtain ⟨n₀, hn₀⟩ := eventually_eq_div_pow_of_mem_adjoin_div hj hjξ.2.1 hz
  obtain ⟨g, hg, rfl⟩ := hn₀ (n₀ + s) (by omega)
  have hgI : g ∈ I := by
    rw [hI]; refine ⟨mem_of_mem_one (pow_le_one_of_le_one hJ _ hg), ?_⟩
    have e : g = j ^ (n₀ + s) * (g / j ^ (n₀ + s)) := by field_simp [hjξ.2.1]
    rw [e]; exact mul_mem_nonunitsIn (pow_mem hjξ.1 _) hzξ
  have hg2 := hs (n₀ + s) (by omega) ⟨by rw [mul_one]; exact hg, hgI⟩
  rw [Nat.add_sub_cancel] at hg2
  refine Submodule.mul_induction_on (C := fun r => r / j ^ (n₀ + s) / u ∈ N) hg2 (fun h hh f hf => ?_)
    (fun x y a b => ?_)
  · have e : h * f / j ^ (n₀ + s) / u = (⟨h / j ^ n₀, hO1B (div_pow_mem_adjoin_div_of_mem_pow n₀ h hh)⟩ : B) • (f / j ^ s / u) := by
      change _ = h / j ^ n₀ * (f / j ^ s / u)
      rw [pow_add]; ring
    rw [e]; exact N.smul_mem _ (hN f hf)
  · simp only [add_div]; exact add_mem a b

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
