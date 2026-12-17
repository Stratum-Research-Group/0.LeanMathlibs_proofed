import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerFormFactorization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.isNoetherianRing_adjoin (L : FunctionFieldForm g K) (s : Finset L.FormField) :
    IsNoetherianRing (Algebra.adjoin L.valuation.integer ((s : Set L.FormField))) :=
  (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg _ ⟨s, rfl⟩

theorem exists_finset_eq_adjoin_inclusion (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) :
    ∃ s : Finset L.FormField, A = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
  classical
  obtain ⟨t, ht⟩ := hA
  have hle : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := le_of_eq hch
  have h1 : ∀ x ∈ t, ∃ s : Finset L.FormField, (∀ y ∈ s, y ∈ L.restrictSubalgebra A) ∧
      x ∈ Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
    intro x hx
    have hxA : x ∈ A := ht ▸ Algebra.subset_adjoin hx
    obtain ⟨n, c, b, hcb, rfl⟩ := exists_eq_sum_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) x (hle hxA)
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

theorem isNoetherianRing_restrictSubalgebra (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) :
    IsNoetherianRing (L.restrictSubalgebra A) := by
  obtain ⟨s, hs⟩ := exists_finset_eq_adjoin_inclusion L A hA hch
  have h := (adjoinHasForm kk g K L s).2
  rw [hs, h]
  exact L.isNoetherianRing_adjoin s

end
end Desingularization.SemistableReduction.LevelIdeals
