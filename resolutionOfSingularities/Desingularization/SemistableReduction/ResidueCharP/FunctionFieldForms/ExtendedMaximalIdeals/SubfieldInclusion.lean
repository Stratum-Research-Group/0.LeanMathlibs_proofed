import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldFiniteClosure
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem FunctionFieldForm.mem_subfield_of_inclusion_eq_algebraMap {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {c : g.Eb} {y : L.FormField}
    (h : L.incl y = algebraMap g.Eb K c) : c ∈ L.E := by
  have hrel : ∑ i : Fin 2, algebraMap g.Eb K ((![1, -c] : Fin 2 → g.Eb) i) * L.incl ((![y, 1] : Fin 2 → L.FormField) i) = 0 := by
    simp [Fin.sum_univ_two, h]
  obtain ⟨e, heE, ⟨i, hi⟩, he⟩ := L.ld 2 _ _ hrel ⟨0, by simp⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, h, ← map_mul, ← map_add] at he
  have he' : e 0 * c + e 1 = 0 := (map_eq_zero (algebraMap g.Eb K)).mp he
  have h0 : e 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at he'
    fin_cases i
    · exact hi h0
    · exact hi he'
  have hc : c = -(e 1) / e 0 := by
    field_simp
    linear_combination he'
  rw [hc]
  exact div_mem (neg_mem (heE 1)) (heE 0)

theorem DiscreteSubfield.exists_subfield_eq_of_le_of_le (L' : DiscreteSubfield g) (E : Subfield g.Eb) (h0 : g.E₀ ≤ E) (h1 : E ≤ L'.E) :
    ∃ L : DiscreteSubfield g, L.E = E := by
  classical
  refine L'.exists_subfield_eq_of_le_of_eq_closure_finset E h0 h1 ?_
  obtain ⟨s₁, hs₁⟩ := L'.fin
  let M : IntermediateField g.E₀ g.Eb := IntermediateField.adjoin g.E₀ (s₁ : Set g.Eb)
  haveI : FiniteDimensional g.E₀ M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (g.isAlgebraic_discreteSubfield x).isIntegral
  let E' : IntermediateField g.E₀ g.Eb :=
    { E with algebraMap_mem' := fun x => h0 x.2 }
  have hL'M : ∀ x ∈ L'.E, x ∈ M := by
    have h : L'.E ≤ M.toSubfield := by
      rw [hs₁]
      refine Subfield.closure_le.mpr ?_
      intro x hx
      show x ∈ M
      rcases hx with hx | hx
      · exact M.algebraMap_mem (⟨x, hx⟩ : g.E₀)
      · exact IntermediateField.subset_adjoin _ _ hx
    exact fun x hx => h hx
  have hE'M : E' ≤ M := fun x hx => hL'M x (h1 hx)
  haveI : FiniteDimensional g.E₀ E' := by
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hE'M).toLinearMap
      (IntermediateField.inclusion hE'M).injective
  have hfg : E'.FG := IntermediateField.fg_of_fg_toSubalgebra E'
    (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_top _).mp (Module.Finite.fg_top (R := g.E₀) (M := E'))))
  obtain ⟨t, ht⟩ := hfg
  refine ⟨t, le_antisymm ?_ ?_⟩
  · let N : IntermediateField g.E₀ g.Eb :=
      { (Subfield.closure ((g.E₀ : Set g.Eb) ∪ (t : Set g.Eb))) with
        algebraMap_mem' := fun x => Subfield.subset_closure (Or.inl x.2) }
    have hN : IntermediateField.adjoin g.E₀ (t : Set g.Eb) ≤ N :=
      IntermediateField.adjoin_le_iff.mpr fun x hx => Subfield.subset_closure (Or.inr hx)
    rw [ht] at hN
    exact fun x hx => hN (show x ∈ E' from hx)
  · refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact h0 hx
    · have : x ∈ E' := ht ▸ IntermediateField.subset_adjoin g.E₀ _ hx
      exact this

end Desingularization.SemistableReduction.LevelIdeals
