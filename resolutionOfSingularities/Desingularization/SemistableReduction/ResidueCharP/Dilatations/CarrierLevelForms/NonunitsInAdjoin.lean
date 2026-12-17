import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterLocalization
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem add_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonunitsIn ξ) (hy : y ∈ nonunitsIn ξ) : x + y ∈ nonunitsIn ξ := by
  rw [← span_nonunitsIn hξ]; exact Submodule.add_mem _ (subset_span hx) (subset_span hy)

theorem mul_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {a x : K} (ha : a ∈ ξ) (hx : x ∈ nonunitsIn ξ) : a * x ∈ nonunitsIn ξ := by
  rw [← span_nonunitsIn hξ]; exact mul_mem_span ha (subset_span hx)

theorem zero_mem_nonunitsIn (ξ : Subalgebra vk.integer K) : (0 : K) ∈ nonunitsIn ξ := ⟨zero_mem _, fun h => h.2.1 rfl⟩

theorem neg_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {x : K} (hx : x ∈ nonunitsIn ξ) : -x ∈ nonunitsIn ξ := by
  have := mul_mem_nonunitsIn hξ (neg_mem (one_mem ξ)) hx
  simpa using this

theorem sub_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonunitsIn ξ) (hy : y ∈ nonunitsIn ξ) : x - y ∈ nonunitsIn ξ := by
  rw [sub_eq_add_neg]; exact add_mem_nonunitsIn hξ hx (neg_mem_nonunitsIn hξ hy)

theorem mem_nonunitsIn_of_mem_span {ξ C : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (h : C ≤ ξ) {S : Set K} (hS : S ⊆ nonunitsIn ξ) {y : K} (hy : y ∈ Submodule.span C S) : y ∈ nonunitsIn ξ := by
  rw [← span_nonunitsIn hξ]; exact span_mono hS (mem_span_of_le h hy)

theorem div_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {x u : K} (hx : x ∈ nonunitsIn ξ) (hu : IsUnitIn ξ u) : x / u ∈ nonunitsIn ξ := by
  rw [div_eq_mul_inv, mul_comm]; exact mul_mem_nonunitsIn hξ hu.2.2 hx

theorem isUnitIn_pow {ξ : Subalgebra vk.integer K} {u : K} (hu : IsUnitIn ξ u) (n : ℕ) : IsUnitIn ξ (u ^ n) :=
  ⟨pow_mem hu.1 n, pow_ne_zero n hu.2.1, by rw [← inv_pow]; exact pow_mem hu.2.2 n⟩

theorem isUnitIn_sub_of_mem_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {b p : K} (hb : IsUnitIn R b) (hp : p ∈ nonunitsIn R) : IsUnitIn R (b - p) := by
  by_contra h
  have h1 : b - p ∈ nonunitsIn R := ⟨sub_mem hb.1 hp.1, h⟩
  have := add_mem_nonunitsIn hR h1 hp
  rw [sub_add_cancel] at this
  exact this.2 hb

variable {R : Subalgebra vk.integer K} {J0 : Set K} {j : K}

theorem div_mem_adjoinSet_of_mem_span (hR : True) {a : K} (ha : a ∈ Submodule.span R J0) : a / j ∈ adjoinSet R ((fun f => f / j) '' J0) := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact subset_adjoin _ _ ⟨x, hx, rfl⟩
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    have : (r • x) / j = (r : K) * (x / j) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    rw [this]; exact mul_mem (le_adjoin _ _ r.2) hx

theorem div_pow_mem_adjoinSet_of_mem_span_pow : ∀ (n : ℕ) (a : K), a ∈ ((Submodule.span R J0) ^ n : Submodule R K) → a / j ^ n ∈ adjoinSet R ((fun f => f / j) '' J0)
  | 0, a, ha => by
    rw [pow_zero, Submodule.mem_one] at ha
    obtain ⟨y, rfl⟩ := ha
    rw [pow_zero, div_one]; exact le_adjoin _ _ y.2
  | n + 1, a, ha => by
    rw [pow_succ] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem m hm m' hm' =>
      have : m * m' / j ^ (n + 1) = (m / j ^ n) * (m' / j) := by rw [pow_succ, mul_div_mul_comm]
      rw [this]; exact mul_mem (div_pow_mem_adjoinSet_of_mem_span_pow n m hm) (div_mem_adjoinSet_of_mem_span trivial hm')
    | add x _ y _ hx hy => rw [add_div]; exact add_mem hx hy

theorem exists_eq_div_pow_of_mem_adjoinSet (hj : j ∈ J0) (hj0 : j ≠ 0) {y : K} (hy : y ∈ adjoinSet R ((fun f => f / j) '' J0)) :
    ∃ N : ℕ, ∃ F ∈ ((Submodule.span R J0) ^ N : Submodule R K), y = F / j ^ N := by
  have hjp : ∀ n : ℕ, j ^ n ∈ ((Submodule.span R J0) ^ n : Submodule R K) := fun n => Submodule.pow_mem_pow _ (subset_span hj) n
  have hR0 : ∀ y ∈ R, ∃ N : ℕ, ∃ F ∈ ((Submodule.span R J0) ^ N : Submodule R K), y = F / j ^ N := fun y hy =>
    ⟨0, y, by rw [pow_zero, Submodule.mem_one]; exact ⟨⟨y, hy⟩, rfl⟩, by rw [pow_zero, div_one]⟩
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact hR0 x hx
    · exact ⟨1, f, by rw [pow_one]; exact subset_span hf, by rw [pow_one]⟩
  | algebraMap r => exact hR0 _ (R.algebraMap_mem r)
  | add x y _ _ hx hy =>
    obtain ⟨N, F, hF, rfl⟩ := hx
    obtain ⟨N', F', hF', rfl⟩ := hy
    refine ⟨N + N', F * j ^ N' + F' * j ^ N, Submodule.add_mem _ ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hF (hjp N')
    · rw [pow_add, mul_comm F']; exact Submodule.mul_mem_mul (hjp N) hF'
    · field_simp
      ring
  | mul x y _ _ hx hy =>
    obtain ⟨N, F, hF, rfl⟩ := hx
    obtain ⟨N', F', hF', rfl⟩ := hy
    exact ⟨N + N', F * F', by rw [pow_add]; exact Submodule.mul_mem_mul hF hF', by rw [pow_add, mul_div_mul_comm]⟩

end
end Desingularization.SemistableReduction.LevelIdeals.Dilatation
