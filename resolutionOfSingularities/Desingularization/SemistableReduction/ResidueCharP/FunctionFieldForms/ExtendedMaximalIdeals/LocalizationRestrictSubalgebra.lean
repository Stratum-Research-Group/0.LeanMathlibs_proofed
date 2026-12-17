import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionalColonForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : IsChartDefinedOverForm L A) {p : Ideal A}
    (hp : p.IsPrime) {x' : L.FormField} (hx : x' ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :
    ∃ (a d : L.FormField) (had : L.incl d ∈ A), L.incl a ∈ A ∧ (⟨L.incl d, had⟩ : A) ∉ p ∧ x' * d = a := by
  obtain ⟨a0, b0, hb0, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp (show L.incl x' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p from hx)
  set D : Set K := fractionalColon (A : Set K) (L.extendIdeal A (({x'} : Finset L.FormField) : Set L.FormField)) ∩ (A : Set K) with hDdef
  have hD : IsIdealDefinedOverForm L A D :=
    isIdealDefinedOverForm_inter integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField hA (fractionalColonHasForm kk g K L A (Or.inl hA) (A : Set K) {x'} (isIdealDefinedOverForm_self L A))
      (isIdealDefinedOverForm_self L A)
  have hxU : L.incl x' ∈ L.extendIdeal A (({x'} : Finset L.FormField) : Set L.FormField) :=
    Submodule.subset_span ⟨x', by simp, rfl⟩
  have hb0D : (b0 : K) ∈ D := by
    refine ⟨fun j hj => ?_, b0.2⟩
    change j ∈ (Submodule.span A (L.incl '' (({x'} : Finset L.FormField) : Set L.FormField)) : Set K) at hj
    rw [Finset.coe_singleton, Set.image_singleton] at hj
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hj
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm (b0 : K), mul_assoc, hab]
    exact A.mul_mem r.2 a0.2
  obtain ⟨n, c, u, hc, hu, hrep⟩ := exists_sum_eq_of_mem_of_isIdealDefinedOverForm hA hD hb0D
  have huA : ∀ i, L.incl (u i) ∈ A := fun i => (hu i).2
  by_contra hne
  apply hb0
  have hall : ∀ i, (⟨L.incl (u i), huA i⟩ : A) ∈ p := by
    intro i
    by_contra hi
    exact hne ⟨x' * u i, u i, huA i, by rw [map_mul]; exact (hu i).1 _ hxU |> fun h => by rwa [mul_comm] at h,
      hi, rfl⟩
  have hb : b0 = ∑ i, (⟨algebraMap g.Eb K (c i), algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A (hc i)⟩ : A) * ⟨L.incl (u i), huA i⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    exact hrep
  rw [hb]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hall i)

end
end Desingularization.SemistableReduction.LevelIdeals
