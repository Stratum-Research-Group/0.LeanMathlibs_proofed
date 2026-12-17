import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationRestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)

theorem specLocalization_discreteSubfield : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)

theorem varietyProperties_discreteSubfield : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties L.valuation (specLocalization_discreteSubfield L) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties L.valuation (specLocalization_discreteSubfield L))

theorem isChartDefinedOverForm_baseChangeSubalgebra (B : Subalgebra L.valuation.integer L.FormField) : IsChartDefinedOverForm L (L.baseChangeSubalgebra B) :=
  le_antisymm (baseChangeSubalgebra_mono L fun _ hb => inclusion_mem_baseChangeSubalgebra L hb) (baseChangeSubalgebra_le L fun _ hb => hb)

theorem restrictSubalgebra_baseChangeSubalgebra (B : Subalgebra L.valuation.integer L.FormField) : L.restrictSubalgebra (L.baseChangeSubalgebra B) = B :=
  le_antisymm (fun x hx => mem_of_inclusion_mem_baseChangeSubalgebra L B (L.integerImage_subset B) x hx) (fun _ hb => inclusion_mem_baseChangeSubalgebra L hb)

variable {L}

theorem restrictSubalgebra_localizationAt {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]; exact p.zero_mem)
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha))
      (Algebra.subset_adjoin (Or.inr ⟨(⟨d, had⟩ : L.restrictSubalgebra A), hd, rfl⟩))
  · exact fun s hs => L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hs

theorem exists_comap_restrictSubalgebraHom_eq {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {q : Ideal (L.restrictSubalgebra A)} (hq : q.IsPrime) :
    ∃ p : Ideal A, p.IsPrime ∧ p.comap (L.restrictSubalgebraHom A) = q := by
  set I' : Set L.FormField := Subtype.val '' (q : Set (L.restrictSubalgebra A)) with hI'
  have hspan : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) I' = I' := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ Submodule.span (L.restrictSubalgebra A) I' := hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact ⟨0, q.zero_mem, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, q.add_mem ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, q.mul_mem_left r ha, rfl⟩
    · exact fun x hx => Submodule.subset_span hx
  have hff := formOfExtendedSubmoduleEq_of_integersSplit integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L A (Or.inl hch) I' hspan
  have hmap : ∀ x : A, x ∈ q.map (L.restrictSubalgebraHom A) → (x : K) ∈ L.extendIdeal A I' := by
    intro x hx
    have hx' : x ∈ Submodule.span A ((L.restrictSubalgebraHom A) '' (q : Set (L.restrictSubalgebra A))) := hx
    clear hx
    show (x : K) ∈ Submodule.span A (L.incl '' I')
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, ⟨a, ha, rfl⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx
  have hdisj : Disjoint (q.map (L.restrictSubalgebraHom A) : Set A) ((q.primeCompl.map (L.restrictSubalgebraHom A) : Submonoid A) : Set A) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, rfl⟩
    have h1 : (b : L.FormField) ∈ L.restrictSet (L.extendIdeal A I') := hmap _ hx
    rw [hff] at h1
    obtain ⟨b', hb', hbb⟩ := h1
    exact hb (by rw [← Subtype.ext hbb]; exact hb')
  obtain ⟨p, hp, hle, hpd⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · intro b hb
    by_contra hbq
    exact Set.disjoint_left.1 hpd hb ⟨b, hbq, rfl⟩
  · exact fun b hb => hle (Ideal.mem_map_of_mem _ hb)

theorem restrictSubalgebra_localizationAt_mem_spec {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) :=
  ⟨p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, restrictSubalgebra_localizationAt hch hp⟩

end
end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
