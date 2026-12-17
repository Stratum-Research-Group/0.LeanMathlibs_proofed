import Desingularization.WeakFactorization.WeightedModels.GeneratorsAndToricPoints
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
open scoped Pointwise

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_add (C : ToricChart k K) (m m' : Fin C.dim → ℤ) : C.monomial (m + m') = C.monomial m * C.monomial m' := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_sum (C : ToricChart k K) (S : Finset ℤ) (g : ℤ → (Fin C.dim → ℤ)) :
    C.monomial (∑ l ∈ S, g l) = ∏ l ∈ S, C.monomial (g l) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [ToricChart.monomial]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add, ih]

theorem sum_mem_cone {C : ToricChart k K} (S : Finset ℤ) {g : ℤ → (Fin C.dim → ℤ)} (h : ∀ l ∈ S, g l ∈ C.exponentCone) :
    ∑ l ∈ S, g l ∈ C.exponentCone := by
  simp only [ToricChart.exponentCone, Set.mem_ofPred_eq] at h ⊢
  intro j hj
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun l hl => h l hl j hj

theorem weight_sum (C : ToricChart k K) (S : Finset ℤ) (g : ℤ → (Fin C.dim → ℤ)) :
    C.weight (∑ l ∈ S, g l) = ∑ l ∈ S, C.weight (g l) := by
  simp only [ToricChart.weight]
  exact map_sum C.weightHom g S

theorem prod_monomial_image_eq (C : ToricChart k K) (S : Finset ℤ) :
    (∏ l ∈ S, C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l}) = C.monomial '' C.weightProductExponents C.exponentCone S := by
  classical
  ext x
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have key : ∀ i, ∃ e : Fin C.dim → ℤ, i ∈ S →
        (e ∈ C.exponentCone ∧ C.weight e = i) ∧ C.monomial e = g i := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨e, he, hge⟩ := hg hi
        exact ⟨e, fun _ => ⟨he, hge⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose e he using key
    refine ⟨∑ l ∈ S, e l, ⟨e, fun l hl => (he l hl).1, rfl⟩, ?_⟩
    rw [monomial_sum]
    exact Finset.prod_congr rfl fun l hl => (he l hl).2
  · rintro ⟨m, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨fun l => C.monomial (g l), fun {l} hl => ⟨g l, hg l hl, rfl⟩, ?_⟩
    exact (monomial_sum C S g).symm

private theorem coe_mem_spanIn_iff {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) (r : R) :
    (r : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R X ↔ r ∈ WeightedModels.idealOf R X := by
  have himg : (Algebra.linearMap R K) '' {r : R | (r : K) ∈ X} = X := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hx
      exact ⟨⟨x, hX hx⟩, hx, rfl⟩
  have hspan : Submodule.span R X =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R {r : R | (r : K) ∈ X}) := by
    rw [Submodule.map_span, himg]
  show (r : K) ∈ (Submodule.span R X : Set K) ↔ r ∈ Submodule.span R {r : R | (r : K) ∈ X}
  rw [SetLike.mem_coe, hspan, Submodule.mem_map]
  constructor
  · rintro ⟨s, hs, hsr⟩
    have : s = r := Subtype.ext hsr
    rwa [← this]
  · intro h
    exact ⟨r, h, rfl⟩

theorem idealOf_congr {R : Subalgebra k K} {X X' : Set K} (hX : X ⊆ R) (hX' : X' ⊆ R)
    (h : _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R X') : WeightedModels.idealOf R X = WeightedModels.idealOf R X' := by
  ext r
  rw [← coe_mem_spanIn_iff hX, ← coe_mem_spanIn_iff hX', h]

theorem idealOf_mul {R : Subalgebra k K} {A B : Set K} (hA : A ⊆ R) (hB : B ⊆ R) :
    WeightedModels.idealOf R {f | ∃ a ∈ A, ∃ b ∈ B, f = a * b} = WeightedModels.idealOf R A * WeightedModels.idealOf R B := by
  unfold WeightedModels.idealOf
  rw [Ideal.span_mul_span']
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, hr⟩
    refine ⟨⟨a, hA ha⟩, ha, ⟨b, hB hb⟩, hb, ?_⟩
    apply Subtype.ext
    simp [hr]
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, by simp⟩

private theorem spanIn_mono {R0 R : Subalgebra k K} (hle : R0 ≤ R) {X : Set K} {y : K}
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R0 X) :
    y ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  change y ∈ Submodule.span R0 X at hy
  change y ∈ Submodule.span R X
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x z _ _ hx hz => exact add_mem hx hz
  | smul a x _ hx =>
    have e : (a • x : K) = ((⟨a, hle a.2⟩ : R) • x : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem idealOf_radical_eq_of_le {R0 R : Subalgebra k K} (hle : R0 ≤ R) {X X0 : Set K} (hX : X ⊆ R0) (hX0 : X0 ⊆ R0)
    (h : _root_.Desingularization.LogRegularModels.radical R0 X = _root_.Desingularization.LogRegularModels.radical R0 X0) : (WeightedModels.idealOf R X).radical = (WeightedModels.idealOf R X0).radical := by
  have key : ∀ {Y Y0 : Set K}, Y ⊆ R0 → Y0 ⊆ R0 →
      _root_.Desingularization.LogRegularModels.radical R0 Y =
        _root_.Desingularization.LogRegularModels.radical R0 Y0 →
      WeightedModels.idealOf R Y ≤ (WeightedModels.idealOf R Y0).radical := by
    intro Y Y0 hY hY0 hrad
    refine Ideal.span_le.mpr ?_
    intro r hr
    have hr' : (r : K) ∈ Y := hr
    have hmem : (r : K) ∈ _root_.Desingularization.LogRegularModels.radical R0 Y :=
      ⟨hY hr', 1, by
        rw [pow_one]
        exact (Submodule.subset_span hr' : (r : K) ∈ Submodule.span R0 Y)⟩
    rw [hrad] at hmem
    obtain ⟨-, n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    rw [← coe_mem_spanIn_iff (hY0.trans hle), SubmonoidClass.coe_pow]
    exact spanIn_mono hle hn
  apply le_antisymm
  · exact Ideal.radical_le_radical_iff.mpr (key hX hX0 h)
  · exact Ideal.radical_le_radical_iff.mpr (key hX0 hX h.symm)

end

end Desingularization.WeakFactorization.WeightedModels
