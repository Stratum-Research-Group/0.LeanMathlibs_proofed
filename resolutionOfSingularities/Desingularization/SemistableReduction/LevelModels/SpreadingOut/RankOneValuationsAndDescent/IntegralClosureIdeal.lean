import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FaithfullyFlatOverForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
open scoped NNReal Pointwise

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem span_spanImage (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) :
    Submodule.span R (L.spanImage R I') = Submodule.span R (L.incl '' I') := by
  unfold FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  exact Submodule.span_eq _

theorem embedding_smul (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (r : L.comapSubalgebra R) (a : L.formField) :
    L.incl (r • a) = (⟨L.incl r, r.2⟩ : R) • L.incl a := by
  rw [Algebra.smul_def, map_mul]; rfl

theorem embedding_mem_span_spanImage_pow (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) (i : ℕ) (y : L.formField)
    (hy : y ∈ ((Submodule.span (L.comapSubalgebra R) I') ^ i : Submodule (L.comapSubalgebra R) L.formField)) :
    L.incl y ∈ ((Submodule.span R (L.spanImage R I')) ^ i : Submodule R K) := by
  rw [span_spanImage, Submodule.span_pow]
  rw [Submodule.span_pow] at hy
  induction hy using Submodule.span_induction with
  | mem t ht =>
    apply Submodule.subset_span
    rw [← Set.image_pow]
    exact ⟨t, ht, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [embedding_smul]; exact Submodule.smul_mem _ _ ha

def integralDependenceSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) (x : L.formField) (n : ℕ) :
    Submodule (L.comapSubalgebra R) L.formField where
  carrier := {y | ∃ c : ℕ → L.formField, (∀ i, c i ∈ ((Submodule.span (L.comapSubalgebra R) I') ^ i : Submodule (L.comapSubalgebra R) L.formField)) ∧
    y = ∑ i ∈ Finset.range n, c (n - i) * x ^ i}
  zero_mem' := ⟨0, fun i => zero_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, fun i => add_mem (hc i) (hd i), by simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r a ⟨c, hc, rfl⟩
    exact ⟨fun i => r • c i, fun i => Submodule.smul_mem _ _ (hc i), by simp [Finset.smul_sum]⟩

theorem mul_pow_mem_integralDependenceSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) (x : L.formField) (n i : ℕ) (hi : i < n)
    (t : L.formField) (ht : t ∈ ((Submodule.span (L.comapSubalgebra R) I') ^ (n - i) : Submodule (L.comapSubalgebra R) L.formField)) :
    t * x ^ i ∈ integralDependenceSubmodule L R I' x n := by
  refine ⟨fun j => if j = n - i then t else 0, fun j => ?_, ?_⟩
  · by_cases h : j = n - i
    · subst h; simpa using ht
    · simp [h]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hj' := Finset.mem_range.1 hj
      have : n - j ≠ n - i := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem mul_embedding_pow_mem_span_integralDependenceSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) (x : L.formField) (n i : ℕ) (hi : i < n)
    (c : K) (hc : c ∈ ((Submodule.span R (L.spanImage R I')) ^ (n - i) : Submodule R K)) :
    c * L.incl x ^ i ∈ Submodule.span R (L.incl '' (integralDependenceSubmodule L R I' x n : Set L.formField)) := by
  rw [span_spanImage, Submodule.span_pow, ← Set.image_pow] at hc
  induction hc using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨t, ht, rfl⟩ := hs
    apply Submodule.subset_span
    refine ⟨t * x ^ i, mul_pow_mem_integralDependenceSubmodule L R I' x n i hi t ?_, by simp⟩
    rw [Submodule.span_pow]
    exact Submodule.subset_span ht
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

end

theorem integralClosureIdealCommutesForm_of_faithfullyFlat (hF : FaithfullyFlatOverForm.{u}) : IntegralClosureIdealCommutesForm.{u} := by
  intro kk _ g K _ _ L R hV hP I' _
  ext x
  constructor
  · rintro ⟨n, c, hn, hc, he⟩
    have h1 : L.incl (x ^ n) ∈ Submodule.span R (L.incl '' (integralDependenceSubmodule L R I' x n : Set L.formField)) := by
      have : L.incl (x ^ n) = - ∑ i ∈ Finset.range n, c (n - i) * L.incl x ^ i := by
        rw [map_pow]; exact eq_neg_of_add_eq_zero_left he
      rw [this]
      exact neg_mem (Submodule.sum_mem _ fun i hi => mul_embedding_pow_mem_span_integralDependenceSubmodule L R I' x n i (Finset.mem_range.1 hi) _ (hc _))
    have h2 := hF kk g K L R (Or.inr ⟨hV, hP⟩) (integralDependenceSubmodule L R I' x n : Set L.formField)
      (by unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq])
    have h3 : x ^ n ∈ (integralDependenceSubmodule L R I' x n : Set L.formField) := by
      rw [← h2]; exact h1
    obtain ⟨d, hd, hx⟩ := h3
    refine ⟨n, fun i => - d i, hn, fun i => neg_mem (hd i), ?_⟩
    rw [hx]; simp
  · rintro ⟨n, c, hn, hc, he⟩
    refine ⟨n, fun i => L.incl (c i), hn, fun i => embedding_mem_span_spanImage_pow L R I' i _ (hc i), ?_⟩
    have := congrArg L.incl he
    simpa using this

theorem integralClosureIdealCommutesForm : IntegralClosureIdealCommutesForm.{u} := integralClosureIdealCommutesForm_of_faithfullyFlat (faithfullyFlatOverForm_of_linearDisjointSymm existsFreeBasisStartingWithOne linearDisjoint_symm)

end Desingularization.SemistableReduction.LevelSubrings
