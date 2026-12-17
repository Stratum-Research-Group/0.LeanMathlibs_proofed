import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem FunctionFieldForm.localizationAt_eq_baseChangePoint_of_isVertical (hp : p.IsPrime) (hA : IsChartDefinedOverForm L A) (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p = L.baseChangePoint (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) := by
  have hq := L.isPrime_comap_restrictSubalgebraHom hp
  have hAS : ∀ x ∈ A, x ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) := by
    intro x hx
    have hx' : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra A) := by rw [← hA]; exact hx
    exact Algebra.adjoin_mono (Set.image_mono fun s hs => mem_localizationAt_of_mem _ hs) hx'
  have hupA : L.baseChangeSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    Algebra.adjoin_le (by rintro _ ⟨s, hs, rfl⟩; exact L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hs)
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact L.mem_baseChangePoint_of_mem_baseChangeSubalgebra _ (hAS x hx)
    · have hn : (⟨(b : K), hAS b b.2⟩ : L.baseChangeSubalgebra _) ∉ L.extendedMaxIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) := by
        intro hn
        obtain ⟨a, d, hd, ha, h⟩ := L.isFractionWithNumeratorIn_of_mem_extendedMaxIdeal hp hV _ hn
        have : b * d = a := Subtype.ext h
        exact (hp.mem_or_mem (this ▸ ha)).elim hb hd
      exact Algebra.subset_adjoin (Or.inr ⟨_, hn, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨u, hu, rfl⟩)
    · exact hupA hx
    · obtain ⟨s, hs, hd⟩ := L.exists_sub_mem_extendedMaxIdeal _ u
      have hsn : s ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) := fun hn =>
        hu (by simpa using Ideal.add_mem _ hd (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn _ hn))
      obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn _ hs hsn
      have hPn := L.isFractionWithNumeratorIn_of_mem_extendedMaxIdeal hp hV _ hd
      obtain ⟨a, b, hb, ha, h⟩ := isFractionWithNumeratorIn_mul hp hPn (L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hsi)
      have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
      have hba : b + a ∉ p := fun hm => hb (by simpa using p.sub_mem hm ha)
      have hba0 : (b : K) + a ≠ 0 := fun h0 =>
        hba (by rw [show b + a = 0 from Subtype.ext (by push_cast; exact h0)]; exact p.zero_mem)
      have hinc0 : L.incl s ≠ 0 := (map_ne_zero _).2 hs0
      push_cast at h
      have hw0 : 1 + L.incl s⁻¹ * ((u : K) - L.incl s) ≠ 0 := by
        intro h0
        apply hba0
        rw [← h]
        linear_combination (b : K) * h0
      have hueq : (u : K) = L.incl s * (1 + L.incl s⁻¹ * ((u : K) - L.incl s)) := by
        rw [map_inv₀]; field_simp; ring
      have hinv : (u : K)⁻¹ = (b : K) * ((b : K) + a)⁻¹ * L.incl s⁻¹ := by
        rw [hueq, ← h, map_inv₀]
        rw [map_inv₀] at hw0
        field_simp
      rw [hinv]
      have h3 := inv_mem_localizationAt_rankOneBase (p := p) hba
      push_cast at h3
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (mem_localizationAt_of_mem_rankOneBase p b.2) h3) (L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hsi)
end

theorem formOfVerticalLocalization_of_split_of_linearIndep (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : FormOfVerticalLocalization.{u} := by
  intro kk _ g K _ _ L A p hp hA hV
  have hq := L.isPrime_comap_restrictSubalgebraHom hp
  have hO : L.integerImage ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
    rintro y ⟨x, hxE, hle, hy⟩
    refine mem_localizationAt_of_mem _ (show L.incl y ∈ A from ?_)
    rw [hy]; exact algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A hle
  have hpisA : L.uniformizerForm ∈ L.restrictSubalgebra A := show L.incl L.uniformizerForm ∈ A by rw [L.inclusion_uniformizerForm]; exact algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A L.lt.le
  have hpi : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) := by
    refine mem_nonunitsIn_localizationAt_of_mul_mem hq (mem_localizationAt_of_mem _ hpisA) (a := ⟨L.uniformizerForm, hpisA⟩) (b := 1)
      ((Ideal.ne_top_iff_one _).1 hq.ne_top) ?_ (by simp)
    have : L.restrictSubalgebraHom A ⟨L.uniformizerForm, hpisA⟩ = ⟨algebraMap g.Eb K L.ϖ, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A L.lt.le⟩ := Subtype.ext L.inclusion_uniformizerForm
    rw [Ideal.mem_comap, this]
    exact algebraMap_mem_of_valuation_lt_one_of_isVertical hp hV L.lt
  obtain ⟨_, hdn, _, _⟩ := isMaximalIdealOfLocalForm_of_split hS hL kk g K L _ hpi (add_mem_nonunitsIn_localizationAt hq)
  have heq := L.localizationAt_eq_baseChangePoint_of_isVertical hp hA hV
  have hdnA : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
    rw [heq]; exact hdn
  exact ⟨by unfold IsPointDefinedOverForm; rw [hdnA]; exact heq, hdnA⟩

end Desingularization.SemistableReduction.LevelIdeals
