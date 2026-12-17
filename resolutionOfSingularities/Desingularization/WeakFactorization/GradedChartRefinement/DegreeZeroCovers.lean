import Desingularization.WeakFactorization.GradedChartRefinement.HomogeneousUnits
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.GradedChartRefinement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

theorem exists_invariant_coefficients_of_sum_eq_one (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hA : F.grading.IsInvariant A) {n : ℕ} (f : Fin n → A)
    (g : Fin n → L) (hg : ∀ i, g i ∈ F.homogeneousPart 0) (h1 : ∑ i, (f i : L) * g i = 1) :
    ∃ c : Fin n → K, (∀ i, F.embedding (c i) ∈ A) ∧ ∑ i, F.embedding (c i) * g i = 1 := by
  classical
  have hdec : ∀ i, ∃ s : Finset (Fin 1 → ℤ), ∃ c : (Fin 1 → ℤ) → L,
      (∀ l, c l ∈ F.grading.pc l ∧ c l ∈ A) ∧ (f i : L) = ∑ l ∈ s, c l :=
    fun i => hG.decomp hA (f i).2
  choose s c hc hsum using hdec
  obtain ⟨d, hd⟩ : ∃ d : Fin n → L, ∀ i, d i = ∑ l ∈ (s i).filter (fun l => l = 0), c i l :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → L, ∀ i, e i = ∑ l ∈ (s i).filter (fun l => ¬ l = 0), c i l :=
    ⟨_, fun _ => rfl⟩
  have hfde : ∀ i, (f i : L) = d i + e i := fun i => by
    rw [hsum i, hd i, he i]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hd0 : ∀ i, d i ∈ F.grading.pc 0 := fun i => by
    rw [hd i]
    refine Submodule.sum_mem _ (fun l hl => ?_)
    have hl0 : l = 0 := (Finset.mem_filter.1 hl).2
    subst hl0
    exact (hc i 0).1
  have hdA : ∀ i, d i ∈ A := fun i => by
    rw [hd i]
    exact Subalgebra.sum_mem _ (fun l _ => (hc i l).2)
  have hg0 : ∀ i, g i ∈ F.grading.pc 0 := fun i => hg i
  have hdg : ∀ i, d i * g i ∈ F.grading.pc 0 := fun i => by
    have h := F.grading.mul 0 0 _ _ (hd0 i) (hg0 i)
    rwa [add_zero] at h
  have heg : ∀ i, e i * g i ∈ ⨆ (j : Fin 1 → ℤ) (_ : j ≠ 0), F.grading.pc j := fun i => by
    rw [he i, Finset.sum_mul]
    refine Submodule.sum_mem _ (fun l hl => ?_)
    have hl0 : l ≠ 0 := (Finset.mem_filter.1 hl).2
    have h := F.grading.mul l 0 _ _ (hc i l).1 (hg0 i)
    rw [add_zero] at h
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hl0 h)
  have hkey : ∑ i, d i * g i = 1 := by
    have h1' : ∑ i, d i * g i + ∑ i, e i * g i = 1 := by
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hfde i, add_mul]
    have hy0 : ∑ i, e i * g i ∈ F.grading.pc 0 := by
      have hy : ∑ i, e i * g i = 1 - ∑ i, d i * g i := by rw [← h1']; ring
      rw [hy]
      exact Submodule.sub_mem _ F.grading.one (Submodule.sum_mem _ (fun i _ => hdg i))
    have hy1 : ∑ i, e i * g i ∈ ⨆ (j : Fin 1 → ℤ) (_ : j ≠ 0), F.grading.pc j :=
      Submodule.sum_mem _ (fun i _ => heg i)
    have hz := (Submodule.disjoint_def.1 (F.grading.indep 0)) _ hy0 hy1
    rw [hz, add_zero] at h1'
    exact h1'
  have hemb : ∀ i, ∃ c' : K, F.embedding c' = d i := fun i => by
    obtain ⟨g', hg'⟩ := (F.mem_grading_iff 0 (d i)).1 (hd0 i)
    exact ⟨g', by rw [hg']; simp⟩
  choose c' hc' using hemb
  refine ⟨c', fun i => ?_, ?_⟩
  · rw [hc' i]
    exact hdA i
  · simp_rw [hc']
    exact hkey

theorem exists_finset_degree_zero_products_cover (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hA : F.grading.IsInvariant A)
    {h : L} (hh : h ∈ A) (hh0 : h ≠ 0) (hhi : h⁻¹ ∈ A) {n : ℤ} (hn : n ≠ 0) (hhn : h ∈ F.homogeneousPart n)
    (hfree : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t) :
    ∃ T : Finset L, (∀ s ∈ T, s ≠ 0 ∧ ∃ a ∈ A, a ∈ F.homogeneousPart 1 ∧ ∃ b ∈ A, b ∈ F.homogeneousPart (-1) ∧ s = a * b) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ s ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn R s) ∧
      (∀ R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A), ∃ s ∈ T, ∃ s0 : K, F.embedding s0 = s ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R0 s0) := by
  classical
  have hle : ∀ {E : Type u} [Field E] [Algebra k E] {A' R' : Subalgebra k E},
      R' ∈ _root_.Desingularization.LogRegularModels.spec A' → A' ≤ R' := by
    intro E _ _ A' R' hR'
    obtain ⟨p, _, rfl⟩ := hR'
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hone : ∀ {E : Type u} [Field E] [Algebra k E] (R' : Subalgebra k E),
      _root_.Desingularization.LogRegularModels.IsUnitIn R' 1 :=
    fun R' => ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  let S : Set L := {s | s ≠ 0 ∧ ∃ a ∈ A, a ∈ F.homogeneousPart 1 ∧ ∃ b ∈ A, b ∈ F.homogeneousPart (-1) ∧ s = a * b}
  have hSA : ∀ s ∈ S, s ∈ A := by
    rintro s ⟨_, a, ha, _, b, hb, _, rfl⟩
    exact A.mul_mem ha hb
  have hS0 : ∀ s ∈ S, s ∈ F.grading.pc 0 := by
    rintro s ⟨_, a, _, ha, b, _, hb, rfl⟩
    have h := F.grading.mul (fun _ => 1) (fun _ => -1) a b ha hb
    have he : ((fun _ => (1 : ℤ)) + fun _ => (-1 : ℤ) : Fin 1 → ℤ) = 0 := by
      funext x; simp
    rwa [he] at h
  have hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ s ∈ S,
      _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
    intro R hR
    obtain ⟨t, ht, htu⟩ := hfree R hR
    obtain ⟨a, ha, ha1, b, hb, hb1, hu⟩ :=
      exists_units_of_degree_one_and_neg_one F hB hG hA hR hh hh0 hhi hn hhn ht htu
    exact ⟨a * b, ⟨hu.2.1, a, ha, ha1, b, hb, hb1, rfl⟩, hu⟩
  have hspan : (1 : L) ∈ Submodule.span A S := by
    have h : (1 : L) ∈ _root_.Desingularization.LogRegularModels.spanIn A S := by
      refine (hB.span_local).2 (fun R hR => ?_)
      obtain ⟨s, hs, hu⟩ := hloc R hR
      have hm := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hs)
      have hx : ((⟨s⁻¹, hu.2.2⟩ : R) • s : L) = 1 := by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact inv_mul_cancel₀ hu.2.1
      rw [hx] at hm
      exact hm
    exact h
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hspan
  have hfg' : ∑ i, (f i : L) * (g i : L) = 1 := by
    rw [← hfg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Subalgebra.smul_def, smul_eq_mul]
  have hgA : ∀ i, (g i : L) ∈ A := fun i => hSA _ (g i).2
  have hg0 : ∀ i, (g i : L) ∈ F.homogeneousPart 0 := fun i => hS0 _ (g i).2
  refine ⟨Finset.univ.image (fun i => (g i : L)), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h0, rest⟩ := (g i).2
    exact ⟨h0, rest⟩
  · intro R hR
    have hR' := (hB.spec_iff.1 hR).1
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (∑ i, (f i : L) * (g i : L)) := by
      rw [hfg']; exact hone R
    obtain ⟨i, _, hi⟩ := exists_isUnitIn_of_sum hB hR' Finset.univ (fun i => (f i : L) * (g i : L))
      (fun i _ => R.mul_mem (hle hR (f i).2) (hle hR (hgA i))) hu
    exact ⟨g i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
      isUnitIn_right_of_mul (hle hR (f i).2) (hle hR (hgA i)) hi⟩
  · intro R0 hR0
    have hR0' := (hB.spec_iff.1 hR0).1
    obtain ⟨c, hcA, hc1⟩ := exists_invariant_coefficients_of_sum_eq_one F hG hA f (fun i => (g i : L)) hg0 hfg'
    have hemb : ∀ i, ∃ s0 : K, F.embedding s0 = (g i : L) := fun i => by
      obtain ⟨g', hg'⟩ := (F.mem_grading_iff 0 (g i : L)).1 (hg0 i)
      exact ⟨g', by rw [hg']; simp⟩
    choose s0 hs0 using hemb
    have hsum0 : ∑ i, c i * s0 i = 1 := by
      apply (F.embedding : K →+* L).injective
      rw [map_sum, map_one]
      simp only [map_mul]
      rw [← hc1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hs0 i]
      rfl
    have hcZ : ∀ i, c i ∈ F.degreeZero A := fun i => hcA i
    have hsZ : ∀ i, s0 i ∈ F.degreeZero A := fun i => by
      show F.embedding (s0 i) ∈ A
      rw [hs0 i]; exact hgA i
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R0 (∑ i, c i * s0 i) := by
      rw [hsum0]; exact hone R0
    obtain ⟨i, _, hi⟩ := exists_isUnitIn_of_sum hB hR0' Finset.univ (fun i => c i * s0 i)
      (fun i _ => R0.mul_mem (hle hR0 (hcZ i)) (hle hR0 (hsZ i))) hu
    exact ⟨g i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, s0 i, hs0 i,
      isUnitIn_right_of_mul (hle hR0 (hcZ i)) (hle hR0 (hsZ i)) hi⟩

end Desingularization.WeakFactorization.GradedChartRefinement
