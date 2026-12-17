import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NonunitsInAdjoin
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {R R' ξ : Subalgebra vk.integer K} {J0 I : Set K} {j : K} {e c M : ℕ}

theorem div_pow_mem_span_adjoinSet_of_mem_pow_mul {n : ℕ} {z : K} (hz : z ∈ ((Submodule.span R J0) ^ n * Submodule.span R I : Submodule R K)) :
    z / j ^ n ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) I := by
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem m hm m' hm' =>
    rw [mul_div_right_comm]
    exact mul_mem_span (div_pow_mem_adjoinSet_of_mem_span_pow n m hm) (mem_span_of_le (le_adjoin _ _) hm')
  | add x _ y _ hx hy =>
    rw [add_div]
    exact Submodule.add_mem _ hx hy

theorem mul_pow_mem_span_adjoinSet_of_mem_nonunitsIn (hξ : IsLocalSubalgebra ξ) (hj : j ∈ J0) (hju : IsUnitIn ξ j)
    (key : ∀ n : ℕ, ∀ f ∈ ((Submodule.span R J0) ^ (n + c) : Submodule R K), f ∈ nonunitsIn ξ → f ∈ ((Submodule.span R J0) ^ n * Submodule.span R I : Submodule R K))
    {y : K} (hy : y ∈ adjoinSet R ((fun f => f / j) '' J0)) (hm : y ∈ nonunitsIn ξ) : y * j ^ c ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) I := by
  obtain ⟨N, F, hF, rfl⟩ := exists_eq_div_pow_of_mem_adjoinSet hj hju.2.1 hy
  have h1 : F * j ^ c ∈ ((Submodule.span R J0) ^ (N + c) : Submodule R K) := by
    rw [pow_add]
    exact Submodule.mul_mem_mul hF (Submodule.pow_mem_pow _ (subset_span hj) c)
  have h2 : F * j ^ c ∈ nonunitsIn ξ := by
    have hmem := mul_mem_nonunitsIn hξ (pow_mem hju.1 (N + c)) hm
    have e1 : j ^ (N + c) * (F / j ^ N) = F * j ^ c := by
      have := hju.2.1
      rw [pow_add]
      field_simp
    rwa [e1] at hmem
  have h3 := div_pow_mem_span_adjoinSet_of_mem_pow_mul (j := j) (key N _ h1 h2)
  rwa [div_mul_eq_mul_div]

theorem div_pow_mem_span_div_of_mem_span (hjR : j ∈ R) (hj0 : j ≠ 0) (hc : c + M ≤ 2 * e) {w : K} (hw : w ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) I) :
    w / j ^ (c + M) ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) ((fun f => f / j ^ (2 * e)) '' I) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    have hx' : x / j ^ (c + M) = j ^ (2 * e - (c + M)) * (x / j ^ (2 * e)) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc
      rw [ht, Nat.add_sub_cancel_left, pow_add]
      field_simp
      try ring
    rw [hx']
    exact mul_mem_span (pow_mem (le_adjoin _ _ hjR) _) (subset_span ⟨x, hx, rfl⟩)
  | zero =>
    rw [zero_div]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_div]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have hs : (r • x) / j ^ (c + M) = r • (x / j ^ (c + M)) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_div_assoc]
    rw [hs]
    exact Submodule.smul_mem _ _ hx

theorem div_pow_mem_span_div_of_mem_nonunitsIn (hξ : IsLocalSubalgebra ξ) (hj : j ∈ J0) (hjR : j ∈ R) (hju : IsUnitIn ξ j)
    (key : ∀ n : ℕ, ∀ f ∈ ((Submodule.span R J0) ^ (n + c) : Submodule R K), f ∈ nonunitsIn ξ → f ∈ ((Submodule.span R J0) ^ n * Submodule.span R I : Submodule R K))
    (hc : c + M ≤ 2 * e) {y : K} (hy : y ∈ adjoinSet R ((fun f => f / j) '' J0)) (hm : y ∈ nonunitsIn ξ) :
    y / j ^ M ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) ((fun f => f / j ^ (2 * e)) '' I) := by
  have h := div_pow_mem_span_div_of_mem_span hjR hju.2.1 hc (mul_pow_mem_span_adjoinSet_of_mem_nonunitsIn hξ hj hju key hy hm)
  have e1 : y * j ^ c / j ^ (c + M) = y / j ^ M := by
    have := hju.2.1
    rw [pow_add]
    field_simp
  rwa [e1] at h

theorem exists_sub_mem_span_of_mem_adjoinSet {C : Subalgebra vk.integer K} {S : Set K} {y : K} (hy : y ∈ adjoinSet C S) : ∃ o ∈ C, y - o ∈ Submodule.span (adjoinSet C S) S := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact subset_span hx⟩
  | algebraMap r => exact ⟨_, C.algebraMap_mem r, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨o, ho, h1⟩ := hx
    obtain ⟨o', ho', h2⟩ := hy
    exact ⟨o + o', add_mem ho ho', by rw [add_sub_add_comm]; exact Submodule.add_mem _ h1 h2⟩
  | mul x y hx' hy' hx hy =>
    obtain ⟨o, ho, h1⟩ := hx
    obtain ⟨o', ho', h2⟩ := hy
    refine ⟨o * o', mul_mem ho ho', ?_⟩
    have hr : x * y - o * o' = x * (y - o') + o' * (x - o) := by ring
    rw [hr]
    exact Submodule.add_mem _ (mul_mem_span hx' h2) (mul_mem_span (le_adjoin _ _ ho') h1)

end
end Desingularization.SemistableReduction.LevelIdeals.Dilatation
