import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelChartProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalChartForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationRestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem restrictSubalgebra_localizationAt (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]
      exact p.zero_mem)
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha))
      (Algebra.subset_adjoin (Or.inr ⟨(⟨d, had⟩ : L.restrictSubalgebra A), hd, rfl⟩))
  · exact fun s hs => L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hs

private theorem exists_isPrime_comap_restrictSubalgebraHom_eq (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {q : Ideal (L.restrictSubalgebra A)} (hq : q.IsPrime) :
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

theorem levelChartProperties_functionFieldForm (L : FunctionFieldForm g K) : LevelChartProperties L :=
  ⟨adjoinHasForm kk g K L, fun A hA hn => (normalChartFormNormalAndReduced kk g K L A hA hn).1, fun _ _ hp hA => restrictSubalgebra_localizationAt L hA hp,
    fun _ hA _ hq => exists_isPrime_comap_restrictSubalgebraHom_eq L hA hq⟩

theorem nonempty_formModel_of_isCoveredByFormCharts (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hL : IsCoveredByFormCharts L X) :
    Nonempty (FormModel L X) :=
  nonempty_formModel_of_levelChartProperties L (levelChartProperties_functionFieldForm L) X hX hL

end

theorem existsModelOfCoveredByFormCharts : ExistsModelOfCoveredByFormCharts.{u} := fun _ _ _ _ _ _ _ L X hX hL => nonempty_formModel_of_isCoveredByFormCharts L X hX hL

end Desingularization.SemistableReduction.LevelIdeals
