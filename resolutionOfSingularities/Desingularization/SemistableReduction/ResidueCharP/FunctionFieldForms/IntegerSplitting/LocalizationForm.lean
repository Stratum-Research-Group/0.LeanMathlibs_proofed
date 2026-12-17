import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IdealColon
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem formOfLocalizationEqOverSubfield : FormOfLocalizationEqOverSubfield.{u} := by
  intro kk _ g B K _ _ L A p hp hA
  apply le_antisymm
  · intro y hy
    have hy' : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := hy
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp hy'
    have hJ := isIdealDefinedOverForm_setOf_mul_inclusion_mem integersSplitOverLevelIntegersOverSubfield linearIndepOverFieldFormOverSubfield hA (isIdealDefinedOverForm_self L A) y
    have hbJ : (b : K) ∈ {x | x ∈ A ∧ x * L.incl y ∈ (A : Set K)} :=
      ⟨b.2, by rw [mul_comm, hab]; exact a.2⟩
    rw [hJ] at hbJ
    change (b : K) ∈ (Submodule.span A
      (L.incl '' L.restrictSet {x | x ∈ A ∧ x * L.incl y ∈ (A : Set K)}) : Set K) at hbJ
    by_contra hne
    apply hb
    have hsub : ∀ x ∈ Submodule.span A
        (L.incl '' L.restrictSet {x | x ∈ A ∧ x * L.incl y ∈ (A : Set K)}),
        x ∈ {x : K | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} := by
      refine mem_of_mem_span_of_closed A _ _ ⟨A.zero_mem, p.zero_mem⟩ ?_ ?_ ?_
      · rintro x ⟨hx, hxp⟩ z ⟨hz, hzp⟩
        exact ⟨A.add_mem hx hz, p.add_mem hxp hzp⟩
      · rintro r hr x ⟨hx, hxp⟩
        exact ⟨A.mul_mem hr hx, p.mul_mem_left (⟨r, hr⟩ : A) hxp⟩
      · rintro _ ⟨c, ⟨hcA, hcy⟩, rfl⟩
        by_contra hcp
        apply hne
        have hc : c ∈ L.restrictSubalgebra A := hcA
        have hcq : (⟨c, hc⟩ : L.restrictSubalgebra A) ∉ p.comap (L.restrictSubalgebraHom A) := fun h => hcp ⟨hcA, h⟩
        have hc0 : c ≠ 0 := by
          intro h0
          apply hcq
          have : (⟨c, hc⟩ : L.restrictSubalgebra A) = 0 := Subtype.ext h0
          rw [this]
          exact Ideal.zero_mem _
        have hd : c * y ∈ L.restrictSubalgebra A := by
          show L.incl (c * y) ∈ A
          rw [map_mul]
          exact hcy
        have hyc : y = (c * y) * (⟨c, hc⟩ : L.restrictSubalgebra A).1⁻¹ := by
          show y = (c * y) * c⁻¹
          field_simp
        rw [hyc]
        exact Subalgebra.mul_mem _ (mem_localizationAt_of_mem _ hd) (inv_mem_localizationAt hcq)
    obtain ⟨_, hbp⟩ := hsub _ hbJ
    exact hbp
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_localizationAt_of_mem_rankOneBase p hx
    · show L.incl (b : L.FormField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
      rw [map_inv₀]
      exact inv_mem_localizationAt_rankOneBase (b := L.restrictSubalgebraHom A b) hb

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
