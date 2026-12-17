import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AddClosureMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LaurentPolynomialIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
open AddMonoidAlgebra

variable {k : Type*} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {G : Type*} [AddCommGroup G]

section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem coeff_mul_of_max_support (D : G → L) (hD : Function.Injective D) (hadd : ∀ a b, D (a + b) = D a + D b)
    (x y : AddMonoidAlgebra k G) (g h : G) (hx : ∀ a ∈ x.coeff.support, D a ≤ D g)
    (hy : ∀ a ∈ y.coeff.support, D a ≤ D h) :
    (x * y).coeff (g + h) = x.coeff g * y.coeff h ∧ ∀ a ∈ (x * y).coeff.support, D a ≤ D (g + h) := by
  classical
  refine ⟨?_, fun a ha => ?_⟩
  · simp_rw [coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single g, Finset.sum_eq_single h, if_pos rfl]
    · exact fun b _ hne => if_neg fun he => hne (add_left_cancel he)
    · intro hh; rw [if_pos rfl, Finsupp.notMem_support_iff.1 hh, mul_zero]
    · refine fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun he => ?_
      have h1 : D a < D g := lt_of_le_of_ne (hx a ha) (hD.ne hne)
      have h2 := add_lt_add_of_lt_of_le h1 (hy b hb)
      rw [← hadd, ← hadd, he] at h2
      exact lt_irrefl _ h2
    · intro hg
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finsupp.notMem_support_iff.1 hg, zero_mul, ite_self]
  · obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y ha)
    rw [hadd, hadd]
    exact add_le_add (hx a1 h1) (hy a2 h2)

theorem coeff_pow_nsmul_of_max_support (D : G → L) (hD : Function.Injective D) (hadd : ∀ a b, D (a + b) = D a + D b)
    (x : AddMonoidAlgebra k G) (g : G) (hx : ∀ a ∈ x.coeff.support, D a ≤ D g) (j : ℕ) :
    (x ^ j).coeff (j • g) = x.coeff g ^ j ∧ ∀ a ∈ (x ^ j).coeff.support, D a ≤ D (j • g) := by
  induction j with
  | zero =>
    refine ⟨by simp [one_def], fun a ha => ?_⟩
    rw [pow_zero, one_def, coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at ha
    subst ha; simp
  | succ j ih =>
    rw [pow_succ, succ_nsmul, pow_succ]
    obtain ⟨h1, h2⟩ := coeff_mul_of_max_support D hD hadd (x ^ j) x (j • g) g ih.2 hx
    exact ⟨by rw [h1, ih.1], h2⟩

end

def supportedIn (M : AddSubmonoid G) : Subalgebra vk.integer (AddMonoidAlgebra k G) where
  carrier := {x | ∀ a ∈ x.coeff.support, a ∈ M}
  mul_mem' := by
    classical
    intro x y hx hy a ha
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y ha)
    exact M.add_mem (hx a1 h1) (hy a2 h2)
  add_mem' := by
    classical
    intro x y hx hy a ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hx a h, hy a h]
  algebraMap_mem' r := by
    intro a ha
    have : (algebraMap vk.integer (AddMonoidAlgebra k G) r).coeff = Finsupp.single 0 (r : k) := by
      simp only [Algebra.algebraMap_eq_smul_one, one_def, AddMonoidAlgebra.smul_single, coeff]
      congr 1; rw [Algebra.smul_def, mul_one]; rfl
    rw [this] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact M.zero_mem

theorem exists_add_of_mem_span_supportedIn (M : AddSubmonoid G) (T : Set (AddMonoidAlgebra k G)) (F : Finset G)
    (hT : ∀ z ∈ T, ∀ a ∈ z.coeff.support, a ∈ F) (y : AddMonoidAlgebra k G)
    (hy : y ∈ Submodule.span (supportedIn (vk := vk) M) T) :
    ∀ a ∈ y.coeff.support, ∃ m ∈ M, ∃ f ∈ F, a = m + f := by
  classical
  induction hy using Submodule.span_induction with
  | mem z hz => exact fun a ha => ⟨0, M.zero_mem, a, hT z hz a ha, (zero_add a).symm⟩
  | zero => intro a ha; simp at ha
  | add z w _ _ hz hw =>
    intro a ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hz a h, hw a h]
  | smul s z _ hz =>
    intro a ha
    rw [Subalgebra.smul_def] at ha
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset _ _ ha)
    obtain ⟨m, hm, f, hf, rfl⟩ := hz a2 h2
    exact ⟨a1 + m, M.add_mem (s.2 a1 h1) hm, f, hf, by abel⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
