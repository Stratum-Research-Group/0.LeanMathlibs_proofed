import Desingularization.WeakFactorization.WeightedModels.WeightIdealProduct
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_radical {R : Subalgebra k K} {X Y : Set K} (hX : X ⊆ R) (hY : Y ⊆ _root_.Desingularization.LogRegularModels.radical R X) : _root_.Desingularization.LogRegularModels.spanIn R Y ⊆ _root_.Desingularization.LogRegularModels.radical R X := by
  classical
  let J : Submodule R K := Submodule.span R X
  let I : Ideal R := Submodule.comap (Algebra.linearMap R K) J
  let M : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : ∀ (r : R) (n : ℕ), Algebra.linearMap R K (r ^ n) = (r : K) ^ n := fun r n => rfl
  have hYM : Y ⊆ M := by
    intro y hy
    obtain ⟨hyR, n, hn⟩ := hY hy
    refine ⟨⟨y, hyR⟩, ⟨n, ?_⟩, rfl⟩
    show Algebra.linearMap R K (⟨y, hyR⟩ ^ n) ∈ J
    rw [key]
    exact hn
  intro x hx
  have hxM : x ∈ M := Submodule.span_le.mpr hYM hx
  obtain ⟨r, ⟨n, hn⟩, rfl⟩ := hxM
  refine ⟨r.2, n, ?_⟩
  have h2 : Algebra.linearMap R K (r ^ n) ∈ J := hn
  rw [key] at h2
  exact h2

theorem isUnitIn_mul_of_base {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  obtain ⟨hxR, hx0, hxi⟩ := hx
  obtain ⟨hyR, hy0, hyi⟩ := hy
  refine ⟨R.mul_mem hxR hyR, mul_ne_zero hx0 hy0, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hxi hyi

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem embedding_mem_spanIn (F : GradedExtension k K L) {R : Subalgebra k K} {R' : Subalgebra k L} (hle : ∀ r ∈ R, F.embedding r ∈ R')
    {S0 : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S0) : F.embedding x ∈ _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' S0) := by
  replace hx : x ∈ Submodule.span R S0 := hx
  show F.embedding x ∈ Submodule.span R' (F.embedding '' S0)
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have h1 : F.embedding (r • y) = (⟨F.embedding r, hle r r.2⟩ : R') • F.embedding y := by
      simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ hy

theorem exists_denominator_of_mem_localizedChart [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {R : Subalgebra k K} {A : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {Sr : Set L} {x : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedChart F R A) Sr) :
    ∃ s ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ F.embedding s * x ∈ _root_.Desingularization.LogRegularModels.spanIn A Sr := by
  classical
  set A0 := F.degreeZero A with hA0
  obtain ⟨p, hp, hRe⟩ := hR
  have hA0R : ∀ y ∈ A0, y ∈ R := fun y hy => by
    rw [hRe]
    exact Algebra.subset_adjoin (Set.mem_union_left _ hy)
  have hembA : ∀ s ∈ A0, F.embedding s ∈ A := fun s hs => hs
  have hone : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
    ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have stepA : ∀ r ∈ R, ∃ s ∈ A0, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ s * r ∈ A0 := by
    intro r hr
    have hr' : r ∈ Algebra.adjoin k ((A0 : Set K) ∪ {x | ∃ b ∉ p, x = (↑b)⁻¹}) := by
      rw [hRe] at hr
      exact hr
    clear hr
    induction hr' using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨b, hb, rfl⟩
      · exact ⟨1, A0.one_mem, hone, by rw [one_mul]; exact hy⟩
      · have hb0 : (b : K) ≠ 0 := by
          intro h
          apply hb
          have hb' : b = 0 := Subtype.ext h
          rw [hb']
          exact p.zero_mem
        refine ⟨b, b.2, ⟨hA0R _ b.2, hb0, ?_⟩, ?_⟩
        · rw [hRe]
          exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩)
        · rw [mul_inv_cancel₀ hb0]
          exact A0.one_mem
    | algebraMap c => exact ⟨1, A0.one_mem, hone, by rw [one_mul]; exact A0.algebraMap_mem c⟩
    | add y z _ _ hy hz =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := hz
      refine ⟨s1 * s2, A0.mul_mem hs1 hs2, isUnitIn_mul_of_base hu1 hu2, ?_⟩
      have e : s1 * s2 * (y + z) = s2 * (s1 * y) + s1 * (s2 * z) := by ring
      rw [e]
      exact A0.add_mem (A0.mul_mem hs2 h1) (A0.mul_mem hs1 h2)
    | mul y z _ _ hy hz =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := hz
      refine ⟨s1 * s2, A0.mul_mem hs1 hs2, isUnitIn_mul_of_base hu1 hu2, ?_⟩
      have e : s1 * s2 * (y * z) = (s1 * y) * (s2 * z) := by ring
      rw [e]
      exact A0.mul_mem h1 h2
  have stepB : ∀ y ∈ localizedChart F R A, ∃ s ∈ A0, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ F.embedding s * y ∈ A := by
    intro y hy
    replace hy : y ∈ Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A : Set L)) := hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, rfl⟩ | hy
      · obtain ⟨s, hs, hu, h⟩ := stepA r hr
        exact ⟨s, hs, hu, by rw [← map_mul]; exact hembA _ h⟩
      · exact ⟨1, A0.one_mem, hone, by rw [map_one, one_mul]; exact hy⟩
    | algebraMap c => exact ⟨1, A0.one_mem, hone, by rw [map_one, one_mul]; exact A.algebraMap_mem c⟩
    | add y z _ _ hy hz =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := hz
      refine ⟨s1 * s2, A0.mul_mem hs1 hs2, isUnitIn_mul_of_base hu1 hu2, ?_⟩
      have e : F.embedding (s1 * s2) * (y + z) = F.embedding s2 * (F.embedding s1 * y) + F.embedding s1 * (F.embedding s2 * z) := by
        rw [map_mul]; ring
      rw [e]
      exact A.add_mem (A.mul_mem (hembA _ hs2) h1) (A.mul_mem (hembA _ hs1) h2)
    | mul y z _ _ hy hz =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := hz
      refine ⟨s1 * s2, A0.mul_mem hs1 hs2, isUnitIn_mul_of_base hu1 hu2, ?_⟩
      have e : F.embedding (s1 * s2) * (y * z) = (F.embedding s1 * y) * (F.embedding s2 * z) := by
        rw [map_mul]; ring
      rw [e]
      exact A.mul_mem h1 h2
  replace hx : x ∈ Submodule.span (localizedChart F R A) Sr := hx
  have stepC : ∃ s ∈ A0, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ F.embedding s * x ∈ Submodule.span A Sr := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, A0.one_mem, hone, by rw [map_one, one_mul]; exact Submodule.subset_span hy⟩
    | zero => exact ⟨1, A0.one_mem, hone, by rw [mul_zero]; exact Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := hz
      refine ⟨s1 * s2, A0.mul_mem hs1 hs2, isUnitIn_mul_of_base hu1 hu2, ?_⟩
      have e : F.embedding (s1 * s2) * (y + z) = (⟨F.embedding s2, hembA _ hs2⟩ : A) • (F.embedding s1 * y) + (⟨F.embedding s1, hembA _ hs1⟩ : A) • (F.embedding s2 * z) := by
        simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
    | smul c y _ hy =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hy
      obtain ⟨s2, hs2, hu2, h2⟩ := stepB c c.2
      refine ⟨s2 * s1, A0.mul_mem hs2 hs1, isUnitIn_mul_of_base hu2 hu1, ?_⟩
      have e : F.embedding (s2 * s1) * (c • y) = (⟨F.embedding s2 * c, h2⟩ : A) • (F.embedding s1 * y) := by
        simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
      rw [e]
      exact Submodule.smul_mem _ _ h1
  obtain ⟨s, hs, hu, h⟩ := stepC
  exact ⟨s, hs, hu, h⟩

end

end Desingularization.WeakFactorization.WeightedModels
