import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (i : K →ₐ[k] K') (μ : K') (R' : Subalgebra vk.integer K') (M : Set K')

def weightZeroSubalgebra : Subalgebra vk.integer K' := Algebra.adjoin vk.integer (Set.range i ∩ (R' : Set K'))

def monomialsOfWeight (n : ℤ) : Set K' := {m | m ∈ Submonoid.closure M ∧ HasWeight i μ n m}

def weightSubmodule (n : ℤ) : Submodule (weightZeroSubalgebra i R') K' := Submodule.span (weightZeroSubalgebra i R') (monomialsOfWeight i μ M n)
end

variable {i : K →ₐ[k] K'} {μ : K'} {R' : Subalgebra vk.integer K'} {M : Set K'}

theorem mem_range_and_mem_of_mem_range_inter {a : K'} (ha : a ∈ weightZeroSubalgebra i R') : a ∈ i.range ∧ a ∈ R' := by
  have : weightZeroSubalgebra i R' ≤ i.range.restrictScalars vk.integer ⊓ R' :=
    Algebra.adjoin_le (fun x hx => ⟨hx.1, hx.2⟩)
  exact this ha

theorem hasWeight_of_mem_weightSubmodule {n : ℤ} {x : K'} (hx : x ∈ weightSubmodule i μ R' M n) : HasWeight i μ n x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact hasWeight_zero i μ n
  | add x y _ _ hx hy => exact hasWeight_add hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact hasWeight_const_mul (mem_range_and_mem_of_mem_range_inter a.2).1 hx

theorem mem_span_weightMonomials_of_mem_weightSubmodule {n : ℤ} {x : K'} (hx : x ∈ weightSubmodule i μ R' M n) :
    x ∈ span R' (monomialsOfWeight i μ M n) := by
  show x ∈ Submodule.span R' (monomialsOfWeight i μ M n)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : K'), (mem_range_and_mem_of_mem_range_inter a.2).2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mul_mem_weightMonomials_add (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : x ∈ monomialsOfWeight i μ M n) (hy : y ∈ monomialsOfWeight i μ M n') :
    x * y ∈ monomialsOfWeight i μ M (n + n') :=
  ⟨Submonoid.mul_mem _ hx.1 hy.1, hasWeight_mul hμ hx.2 hy.2⟩

theorem mul_mem_weightSubmodule_add (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : x ∈ weightSubmodule i μ R' M n)
    (hy : y ∈ weightSubmodule i μ R' M n') :
    x * y ∈ weightSubmodule i μ R' M (n + n') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (mul_mem_weightMonomials_add hμ hx hy)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem mul_mem_iSup_weightSubmodule (hμ : μ ≠ 0) {x y : K'} (hx : x ∈ ⨆ n, weightSubmodule i μ R' M n)
    (hy : y ∈ ⨆ n, weightSubmodule i μ R' M n) :
    x * y ∈ ⨆ n, weightSubmodule i μ R' M n := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ n, weightSubmodule i μ R' M n) hx ?_ ?_ ?_
  · intro n x hx
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ n, weightSubmodule i μ R' M n) hy ?_ ?_ ?_
    · intro n' y hy; exact Submodule.mem_iSup_of_mem (n + n') (mul_mem_weightSubmodule_add hμ hx hy)
    · show x * 0 ∈ _; rw [mul_zero]; exact Submodule.zero_mem _
    · intro y z hy hz; show x * (y + z) ∈ _; rw [mul_add]; exact Submodule.add_mem _ hy hz
  · show 0 * y ∈ _; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x z hx hz; show (x + z) * y ∈ _; rw [add_mul]; exact Submodule.add_mem _ hx hz

theorem one_mem_weightMonomials_zero : (1 : K') ∈ monomialsOfWeight i μ M 0 := ⟨Submonoid.one_mem _, 1, by simp⟩

theorem mem_weightSubmodule_zero_of_mem_range_inter {a : K'} (ha : a ∈ weightZeroSubalgebra i R') : a ∈ weightSubmodule i μ R' M 0 := by
  have : a = (⟨a, ha⟩ : weightZeroSubalgebra i R') • (1 : K') := by rw [Subalgebra.smul_def]; simp
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span one_mem_weightMonomials_zero)

theorem mem_iSup_weightSubmodule_of_mem_adjoin (hμ : μ ≠ 0) (hM : ∀ m ∈ M, ∃ g, ∃ n : ℤ, m = i g * μ ^ n) {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer ((Set.range i ∩ (R' : Set K')) ∪ M)) :
    x ∈ ⨆ n, weightSubmodule i μ R' M n := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submodule.mem_iSup_of_mem 0 (mem_weightSubmodule_zero_of_mem_range_inter (Algebra.subset_adjoin hx))
    · obtain ⟨g, n, rfl⟩ := hM _ hx
      exact Submodule.mem_iSup_of_mem n
        (Submodule.subset_span ⟨Submonoid.subset_closure hx, g, rfl⟩)
  | algebraMap r => exact Submodule.mem_iSup_of_mem 0 (mem_weightSubmodule_zero_of_mem_range_inter (Subalgebra.algebraMap_mem _ r))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_iSup_weightSubmodule hμ hx hy

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
