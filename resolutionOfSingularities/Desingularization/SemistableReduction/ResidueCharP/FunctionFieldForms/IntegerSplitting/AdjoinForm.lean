import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormFieldChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_sum_eq_of_mem_baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (BL : Subalgebra L.valuation.integer L.FormField) (z : K) (hz : z ∈ L.baseChangeSubalgebra BL) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1 ∧ b i ∈ BL) ∧
      z = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i) := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin g.vE.integer (L.incl '' (BL : Set L.FormField))) := hz
  rw [Algebra.adjoin_eq_span] at h1
  have hcl : (Submonoid.closure (L.incl '' (BL : Set L.FormField)) : Set K) = L.incl '' (BL : Set L.FormField) := by
    have : L.incl '' (BL : Set L.FormField) =
        ((BL.toSubsemiring.toSubmonoid.map (L.incl : L.FormField →* K) : Submonoid K) : Set K) := rfl
    rw [this, Submonoid.closure_eq]
  rw [hcl, Submodule.mem_span_image_iff_exists_fun] at h1
  obtain ⟨t, ht, c, hsum⟩ := h1
  refine ⟨t.card, fun i => (c (t.equivFin.symm i) : g.Eb), fun i => (t.equivFin.symm i : L.FormField),
    fun i => ⟨(c (t.equivFin.symm i)).2, ht (t.equivFin.symm i).2⟩, ?_⟩
  rw [← hsum, ← Equiv.sum_comp t.equivFin.symm]
  exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _

theorem mem_of_inclusion_mem_baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (D : Subalgebra L.valuation.integer L.FormField) (x : L.FormField)
    (hx : L.incl x ∈ L.baseChangeSubalgebra D) : x ∈ D := by
  obtain ⟨n, c, b, hcb, h⟩ := exists_sum_eq_of_mem_baseChangeSubalgebra L D _ hx
  obtain ⟨b', hb', hxb⟩ := exists_integerImage_combination_of_inclusion_eq_sum integersSplitOverLevelIntegersOverSubfield linearIndepOverFieldFormOverSubfield L c (fun i => (hcb i).1) b x h
  rw [hxb]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (L.integerImage_subset D (hb' i)) (hcb i).2

end

theorem adjoinHasFormOverSubfield : AdjoinHasFormOverSubfield.{u} := by
  intro kk _ g B K _ _ L s
  have hs : ∀ x ∈ s, x ∈ L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) :=
    fun x hx => Algebra.subset_adjoin (s := L.incl '' (s : Set L.FormField)) ⟨x, hx, rfl⟩
  constructor
  · show _ = L.baseChangeSubalgebra _
    apply le_antisymm
    · exact Algebra.adjoin_mono (Set.image_mono fun x hx => hs x hx)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
  · apply le_antisymm
    · intro x hx
      refine mem_of_inclusion_mem_baseChangeSubalgebra L _ x ?_
      have hle : Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) ≤
          L.baseChangeSubalgebra (Algebra.adjoin L.valuation.integer ((s : Set L.FormField))) :=
        Algebra.adjoin_mono (Set.image_mono fun y hy => Algebra.subset_adjoin hy)
      exact hle hx
    · refine Algebra.adjoin_le ?_
      intro y hy
      exact hs y hy

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
