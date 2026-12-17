import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationUniformizerPower
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_subfieldIntegers_of_mem_adjoin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {y : L.formField} (hy : y ∈ Algebra.adjoin kk L.subfieldIntegers) : y ∈ L.subfieldIntegers := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap c => exact ⟨algebraMap kk g.Eb c, L.E.algebraMap_mem c, g.valuation_algebraMap_le_one c, L.compat c⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha1, hxa⟩ := hx
    obtain ⟨b, hb, hb1, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, g.vE.map_add_le ha1 hb1, by rw [map_add, map_add, hxa, hyb]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, ha1, hxa⟩ := hx
    obtain ⟨b, hb, hb1, hyb⟩ := hy
    exact ⟨a * b, mul_mem ha hb, by rw [map_mul]; exact mul_le_one' ha1 hb1, by rw [map_mul, map_mul, hxa, hyb]⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isNoetherianRing_adjoin_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : IsNoetherianRing (Algebra.adjoin kk L.subfieldIntegers) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hk : ∀ y : Algebra.adjoin kk L.subfieldIntegers, y ≠ 0 → ∃ k : ℕ, ∃ x ∈ L.E, L.incl (y : L.formField) = algebraMap g.Eb K x ∧ x ≠ 0 ∧
      g.vE x = g.vE L.ϖ ^ k := by
    intro y hy
    obtain ⟨x, hx, hx1, hyx⟩ := L.mem_subfieldIntegers_of_mem_adjoin y.2
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hyx
      exact hy (Subtype.ext ((map_eq_zero L.incl).mp hyx))
    obtain ⟨k, hk⟩ := L.toDiscretelyValuedSubfield.exists_valuation_eq_uniformizer_pow x hx hx0 hx1
    exact ⟨k, x, hx, hyx, hx0, hk⟩
  have hex : ∃ k : ℕ, ∃ y ∈ I, ∃ x ∈ L.E, L.incl ((y : Algebra.adjoin kk L.subfieldIntegers) : L.formField) = algebraMap g.Eb K x ∧ x ≠ 0 ∧
      g.vE x = g.vE L.ϖ ^ k := by
    obtain ⟨k, h⟩ := hk a ha0
    exact ⟨k, a, haI, h⟩
  obtain ⟨y₀, hy₀I, x₀, hx₀, hyx₀, hx₀0, hv₀⟩ := Nat.find_spec hex
  refine ⟨{y₀}, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_singleton]
    exact (Ideal.span_singleton_le_iff_mem I).mpr hy₀I
  · intro y hy
    rw [Finset.coe_singleton]
    by_cases hy0 : y = 0
    · rw [hy0]; exact Submodule.zero_mem _
    obtain ⟨k, x, hx, hyx, hx0, hv⟩ := hk y hy0
    have hkk : Nat.find hex ≤ k := Nat.find_min' hex ⟨y, hy, x, hx, hyx, hx0, hv⟩
    have hq : g.vE (x / x₀) ≤ 1 := by
      rw [map_div₀, hv, hv₀]
      refine (div_le_one (pos_iff_ne_zero.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr L.ne)))).mpr ?_
      exact pow_le_pow_of_le_one zero_le' L.lt.le hkk
    obtain ⟨z, hz⟩ := L.base (x / x₀) (div_mem hx hx₀)
    have hzO : z ∈ Algebra.adjoin kk L.subfieldIntegers := Algebra.subset_adjoin ⟨x / x₀, div_mem hx hx₀, hq, hz⟩
    refine Ideal.mem_span_singleton'.mpr ⟨⟨z, hzO⟩, Subtype.ext (L.incl.injective ?_)⟩
    show L.incl (z * (y₀ : L.formField)) = L.incl (y : L.formField)
    rw [map_mul, hz, hyx₀, hyx, ← map_mul, div_mul_cancel₀ _ hx₀0]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isNoetherianRing_adjoin_subfieldIntegers_union (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Finset L.formField) :
    IsNoetherianRing (Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField))) := by
  haveI := L.isNoetherianRing_adjoin_subfieldIntegers
  have hft : Algebra.FiniteType (Algebra.adjoin kk L.subfieldIntegers) (Algebra.adjoin (Algebra.adjoin kk L.subfieldIntegers) (s : Set L.formField)) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨s, rfl⟩
  have hN : IsNoetherianRing (Algebra.adjoin (Algebra.adjoin kk L.subfieldIntegers) (s : Set L.formField)) :=
    Algebra.FiniteType.isNoetherianRing (Algebra.adjoin kk L.subfieldIntegers) _
  rw [Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hN

theorem exists_finset_eq_adjoin_image_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) :
    ∃ s : Finset L.formField, A = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField)) := by
  classical
  obtain ⟨t, ht⟩ := hA
  have hle : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra A) := le_of_eq hch
  have h1 : ∀ x ∈ t, ∃ s : Finset L.formField, (∀ y ∈ s, y ∈ L.comapSubalgebra A) ∧ x ∈ Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField)) := by
    intro x hx
    have hxA : x ∈ A := ht ▸ Algebra.subset_adjoin hx
    obtain ⟨n, c, b, hcb, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.comapSubalgebra A) x (hle hxA)
    refine ⟨Finset.univ.image b, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hcb i).2
    · refine sum_mem fun i _ => mul_mem ?_ (Algebra.subset_adjoin ⟨b i, by simp, rfl⟩)
      exact Subalgebra.algebraMap_mem _ (⟨c i, (hcb i).1⟩ : g.vE.integer)
  choose! S hS1 hS2 using h1
  refine ⟨t.biUnion S, le_antisymm ?_ ?_⟩
  · rw [← ht]
    refine Algebra.adjoin_le fun x hx => ?_
    refine Algebra.adjoin_mono (Set.image_mono ?_) (hS2 x hx)
    exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S hx)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    exact hS1 x hx y hyx

theorem isNoetherianRing_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) :
    IsNoetherianRing (L.comapSubalgebra A) := by
  obtain ⟨s, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_eq_adjoin_image_embedding L A hA hch
  have h := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s).2
  rw [hs, h]
  exact L.isNoetherianRing_adjoin_subfieldIntegers_union s

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
