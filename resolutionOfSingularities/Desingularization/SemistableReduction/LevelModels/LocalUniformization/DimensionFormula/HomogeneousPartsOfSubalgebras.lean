import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

def homogeneousPartsSup (G : TorusGrading vk K j) (P : Submodule vk.integer K) : Submodule vk.integer K := ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ P

theorem eq_zero_of_sum_component_eq_zero (G : TorusGrading vk K j) (u : Finset (Fin j → ℤ)) (e : (Fin j → ℤ) → K)
    (he : ∀ l ∈ u, e l ∈ G.pc l) (hs0 : ∑ l ∈ u, e l = 0) : ∀ l ∈ u, e l = 0 := by
  classical
  intro l hl
  have h1 : e l = -∑ m ∈ u.erase l, e m := by
    rw [← Finset.add_sum_erase u e hl] at hs0
    exact eq_neg_of_add_eq_zero_left hs0
  have h2 : e l ∈ ⨆ (m) (_ : m ≠ l), G.pc m := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm => ?_)
    have hml : m ≠ l := Finset.ne_of_mem_erase hm
    exact (le_iSup₂ (f := fun m (_ : m ≠ l) => G.pc m) m hml) (he m (Finset.mem_of_mem_erase hm))
  exact Submodule.disjoint_def.mp (G.indep l) _ (he l hl) h2

theorem mem_homogeneousPartsSup_of_mem_component (G : TorusGrading vk K j) {P : Submodule vk.integer K} {l : Fin j → ℤ} {x : K} (h1 : x ∈ G.pc l)
    (h2 : x ∈ P) : x ∈ homogeneousPartsSup G P :=
  (le_iSup (fun m => (G.pc m).restrictScalars vk.integer ⊓ P) l) (Submodule.mem_inf.mpr ⟨h1, h2⟩)

theorem mul_mem_homogeneousPartsSup (G : TorusGrading vk K j) {P Q Z : Submodule vk.integer K}
    (h : ∀ x y, x ∈ P → y ∈ Q → x * y ∈ Z) {x y : K} (hx : x ∈ homogeneousPartsSup G P) (hy : y ∈ homogeneousPartsSup G Q) :
    x * y ∈ homogeneousPartsSup G Z := by
  unfold homogeneousPartsSup at hx hy
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousPartsSup G Z) _ hx ?_ (by simp) ?_
  · intro l x hx
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousPartsSup G Z) _ hy ?_ (by simp) ?_
    · intro l' y hy
      exact mem_homogeneousPartsSup_of_mem_component G (G.mul l l' x y (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hy).1)
        (h x y (Submodule.mem_inf.mp hx).2 (Submodule.mem_inf.mp hy).2)
    · intro y y' h1 h2
      rw [mul_add]
      exact add_mem h1 h2
  · intro x x' h1 h2
    rw [add_mul]
    exact add_mem h1 h2

theorem exists_sum_component_eq_of_mem_homogeneousPartsSup (G : TorusGrading vk K j) {P : Submodule vk.integer K} {x : K} (hx : x ∈ homogeneousPartsSup G P) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ P) ∧
      (∀ l ∉ s, c l = 0) ∧ x = ∑ l ∈ s, c l := by
  unfold homogeneousPartsSup at hx
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
  exact ⟨f.support, f, fun l => Submodule.mem_inf.mp (hf l),
    fun l hl => Finsupp.notMem_support_iff.mp hl, rfl⟩

theorem component_mem_of_sum_mem (G : TorusGrading vk K j) {N : Submodule vk.integer K} (hN : N ≤ homogeneousPartsSup G N)
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ G.pc l)
    (hy : (∑ l ∈ s, c l) ∈ N) : ∀ l ∈ s, c l ∈ N := by
  classical
  obtain ⟨t, d, hd, hd0, hsum⟩ := exists_sum_component_eq_of_mem_homogeneousPartsSup G (hN hy)
  have key := eq_zero_of_sum_component_eq_zero G (s ∪ t) (fun l => (if l ∈ s then c l else 0) - d l)
    (fun l _ => Submodule.sub_mem _ (by split_ifs; exact hc l; exact Submodule.zero_mem _) (hd l).1)
    (by
      have h2 : ∑ l ∈ s ∪ t, d l = ∑ l ∈ t, d l :=
        (Finset.sum_subset Finset.subset_union_right fun l _ hl => hd0 l hl).symm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left, h2, ← hsum,
        sub_self])
  intro l hl
  have := key l (Finset.mem_union_left _ hl)
  simp only [hl, if_true, sub_eq_zero] at this
  rw [this]
  exact (hd l).2

theorem span_le_homogeneousPartsSup (G : TorusGrading vk K j) {A : Subalgebra vk.integer K} {S : Set K} (hA : G.IsHomogeneousSubalgebra A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) :
    (Submodule.span A S).restrictScalars vk.integer ≤ homogeneousPartsSup G ((Submodule.span A S).restrictScalars vk.integer) := by
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := hS x hx
    exact mem_homogeneousPartsSup_of_mem_component G hl (Submodule.subset_span hx)
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ h =>
    have ha : (a : K) ∈ homogeneousPartsSup G (Subalgebra.toSubmodule A) := hA a.2
    have := mul_mem_homogeneousPartsSup G (P := Subalgebra.toSubmodule A)
      (Q := (Submodule.span A S).restrictScalars vk.integer) (Z := (Submodule.span A S).restrictScalars vk.integer)
      (fun x y hx hy => by
        have := Submodule.smul_mem (Submodule.span A S) (⟨x, hx⟩ : A) hy
        simpa [Subalgebra.smul_def] using this) ha h
    simpa [Subalgebra.smul_def] using this

theorem exists_finite_isHomogeneous_adjoin_eq_of_fg (G : TorusGrading vk K j) {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) (hfg : A.FG) :
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin vk.integer T := by
  classical
  obtain ⟨t, ht⟩ := hfg
  have hmem : ∀ x : t, (x : K) ∈ Subalgebra.toSubmodule A := fun x => by
    rw [Subalgebra.mem_toSubmodule, ← ht]
    exact Algebra.subset_adjoin x.2
  choose s c hc _ hsum using fun x : t => exists_sum_component_eq_of_mem_homogeneousPartsSup G (hA (hmem x))
  refine ⟨⋃ x : t, (fun l => c x l) '' (s x : Set _),
    Set.finite_iUnion fun x => (s x).finite_toSet.image _, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_iUnion, Set.mem_image] at hf
    obtain ⟨x, l, -, rfl⟩ := hf
    exact ⟨l, (hc x l).1⟩
  · apply le_antisymm
    · rw [← ht, Algebra.adjoin_le_iff]
      intro x hx
      rw [show x = _ from hsum ⟨x, hx⟩]
      exact Subalgebra.sum_mem _ fun l hl =>
        Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨⟨x, hx⟩, l, hl, rfl⟩)
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Set.mem_iUnion, Set.mem_image] at hf
      obtain ⟨x, l, -, rfl⟩ := hf
      exact (hc x l).2

theorem isHomogeneousSubalgebra_adjoin_union (G : TorusGrading vk K j) {A : Subalgebra vk.integer K} {S : Set K} (hA : G.IsHomogeneousSubalgebra A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) : G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer ((A : Set K) ∪ S)) := by
  intro x hx
  change x ∈ homogeneousPartsSup G _
  rw [Subalgebra.mem_toSubmodule] at hx
  have hAB : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (Algebra.adjoin vk.integer ((A : Set K) ∪ S)) :=
    fun y hy => (Algebra.subset_adjoin (Or.inl hy) : y ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ S))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (iSup_mono fun l => inf_le_inf_left _ hAB) (hA hx)
    · obtain ⟨l, hl⟩ := hS x hx
      exact mem_homogeneousPartsSup_of_mem_component G hl (Algebra.subset_adjoin (Or.inr hx))
  | algebraMap r =>
    have : algebraMap vk.integer K r ∈ G.pc 0 := by
      have h := Submodule.smul_mem ((G.pc 0).restrictScalars vk.integer) r G.one
      rwa [← Algebra.algebraMap_eq_smul_one] at h
    exact mem_homogeneousPartsSup_of_mem_component G this (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_homogeneousPartsSup G (fun x y hx hy => Subalgebra.mul_mem _ hx hy) h1 h2

theorem exists_sum_component_eq_of_mem_subalgebra {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {x : K}
    (hA : G.IsHomogeneousSubalgebra A) (hx : x ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l := by
  obtain ⟨s, c, hc, -, h⟩ := exists_sum_component_eq_of_mem_homogeneousPartsSup G (hA hx)
  exact ⟨s, c, hc, h⟩

theorem component_mem_span_of_sum_mem_span {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hA : G.IsHomogeneousSubalgebra A) (hS : ∀ f ∈ S, IsHomogeneous G f)
    (hc : ∀ l, c l ∈ G.pc l) (h : (∑ l ∈ s, c l) ∈ span A S) : ∀ l ∈ s, c l ∈ span A S :=
  component_mem_of_sum_mem G (span_le_homogeneousPartsSup G hA hS) s c hc h

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties
