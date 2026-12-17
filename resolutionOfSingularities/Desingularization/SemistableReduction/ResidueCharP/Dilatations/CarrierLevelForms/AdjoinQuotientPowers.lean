import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalSubalgebraUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem pow_le_one_of_le_one {O : Subalgebra vk.integer K} {J : Submodule O K} (hJ : J ≤ 1) (n : ℕ) : J ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hJ).trans (by simp)

theorem mem_of_mem_one {O : Subalgebra vk.integer K} {x : K} (h : x ∈ (1 : Submodule O K)) : x ∈ O := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 h; exact y.2

theorem mem_one_of_mem {O : Subalgebra vk.integer K} {x : K} (h : x ∈ O) : x ∈ (1 : Submodule O K) :=
  Submodule.mem_one.2 ⟨⟨x, h⟩, rfl⟩

theorem exists_eq_div_pow_of_mem_adjoin_div {O : Subalgebra vk.integer K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) :
    ∀ z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)),
      ∃ n, ∃ g ∈ J ^ n, z = g / j ^ n := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, x, by rw [pow_zero]; exact mem_one_of_mem hx, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | algebraMap r => exact ⟨0, algebraMap vk.integer K r, by rw [pow_zero]; exact mem_one_of_mem (O.algebraMap_mem r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * j ^ m + g' * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj m)
    · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hg' (Submodule.pow_mem_pow _ hj n)
    · field_simp; ring
  | mul x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * g', ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg hg'
    · rw [pow_add, div_mul_div_comm]

theorem eventually_eq_div_pow_of_mem_adjoin_div {O : Subalgebra vk.integer K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) {z : K}
    (hz : z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K))) :
    ∃ n₀, ∀ n ≥ n₀, ∃ g ∈ J ^ n, z = g / j ^ n := by
  obtain ⟨m, g, hg, rfl⟩ := exists_eq_div_pow_of_mem_adjoin_div hj hj0 z hz
  refine ⟨m, fun n hn => ⟨g * j ^ (n - m), ?_, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]; field_simp

theorem div_pow_mem_adjoin_div_of_mem_pow {O : Subalgebra vk.integer K} {J : Submodule O K} {j : K} :
    ∀ n, ∀ g ∈ J ^ n, g / j ^ n ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [pow_zero, div_one] at hg ⊢
    exact Algebra.subset_adjoin (Or.inl (mem_of_mem_one hg))
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun m hm f hf => ?_) (fun x y a b => ?_)
    · have e : m * f / j ^ (n + 1) = m / j ^ n * (f / j) := by rw [pow_succ, div_mul_div_comm]
      rw [e]; exact Subalgebra.mul_mem _ (ih m hm) (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rw [add_div]; exact add_mem a b

theorem exists_sub_mem_of_mem_adjoin_union {S1 S2 S3 : Set K} {B : Subalgebra vk.integer K} (hAB : Algebra.adjoin vk.integer (S1 ∪ S2 ∪ S3) ≤ B)
    (P : Submodule B K) (h2 : S2 ⊆ P) (h3 : S3 ⊆ P) :
    ∀ a ∈ Algebra.adjoin vk.integer (S1 ∪ S2 ∪ S3), ∃ n ∈ Algebra.adjoin vk.integer S1, a - n ∈ P := by
  have h1 : Algebra.adjoin vk.integer S1 ≤ Algebra.adjoin vk.integer (S1 ∪ S2 ∪ S3) :=
    Algebra.adjoin_mono (Set.subset_union_left.trans Set.subset_union_left)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | hx
    · exact ⟨x, Algebra.subset_adjoin hx, by simp⟩
    · exact ⟨0, zero_mem _, by simpa using h2 hx⟩
    · exact ⟨0, zero_mem _, by simpa using h3 hx⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, hn, hxn⟩ := a
    obtain ⟨n', hn', hyn⟩ := b
    exact ⟨n + n', add_mem hn hn', by rw [add_sub_add_comm]; exact add_mem hxn hyn⟩
  | mul x y hx _ a b =>
    obtain ⟨n, hn, hxn⟩ := a
    obtain ⟨n', hn', hyn⟩ := b
    refine ⟨n * n', mul_mem hn hn', ?_⟩
    have e : x * y - n * n' = (⟨x, hAB hx⟩ : B) • (y - n') + (⟨n', hAB (h1 hn')⟩ : B) • (x - n) := by
      simp only [Subalgebra.smul_def]; ring
    rw [e]; exact add_mem (P.smul_mem _ hyn) (P.smul_mem _ hxn)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
