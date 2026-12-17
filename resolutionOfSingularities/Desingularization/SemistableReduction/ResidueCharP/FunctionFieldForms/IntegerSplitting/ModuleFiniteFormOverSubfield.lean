import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormFieldChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_integer_span_of_mem_adjoin_image (L : FunctionFieldFormOver g B K) (T : Subalgebra L.valuation.integer L.FormField) :
    ∀ x ∈ Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)),
      x ∈ Submodule.span g.vE.integer (L.incl '' (T : Set L.FormField)) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h1 : algebraMap g.vE.integer K r = r • L.incl 1 := by
      rw [map_one, Algebra.smul_def, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, T.one_mem, rfl⟩)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, rfl⟩
    exact ⟨a' * b', T.mul_mem ha' hb', map_mul _ _ _⟩

theorem mem_span_of_mem_integer_span_of_subset_span (A : Subalgebra g.vE.integer K) (G H : Set K) (hGH : G ⊆ Submodule.span A H) :
    ∀ x ∈ Submodule.span g.vE.integer G, x ∈ Submodule.span A H := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hGH hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h := Submodule.smul_mem (Submodule.span A H)
      (⟨algebraMap g.vE.integer K c, A.algebraMap_mem c⟩ : A) hx
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    rw [Algebra.smul_def]
    exact h

theorem isChartDefinedOverForm_baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (T : Subalgebra L.valuation.integer L.FormField) : IsChartDefinedOverForm L (L.baseChangeSubalgebra T) := by
  unfold IsChartDefinedOverForm
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Algebra.subset_adjoin ⟨y, hy, rfl⟩, rfl⟩
  · rw [FunctionFieldFormOver.baseChangeSubalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact hy

end

theorem moduleFiniteIffFormFinite_of_integersSplit_of_linearIndep (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) : ModuleFiniteIffFormFiniteOverSubfield.{u} := by
  classical
  intro kk _ g B₀ K _ _ L A B hA hB hAB
  constructor
  · rintro ⟨s, hs⟩
    have hx : ∀ x ∈ s, ∃ T : Finset L.FormField, (T : Set L.FormField) ⊆ (L.restrictSubalgebra B : Set L.FormField) ∧
        x ∈ Submodule.span g.vE.integer (L.incl '' (T : Set L.FormField)) := by
      intro x hxs
      have hxB : x ∈ B := by
        have : x ∈ (B : Set K) := by rw [hs]; exact Submodule.subset_span hxs
        exact this
      have h1 : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra B) := (le_of_eq hB) hxB
      obtain ⟨T0, hT0, hxT0⟩ :=
        Submodule.mem_span_finite_of_mem_span (mem_integer_span_of_mem_adjoin_image L (L.restrictSubalgebra B) x h1)
      obtain ⟨T, hT, rfl⟩ := Finset.subset_set_image_iff.mp hT0
      exact ⟨T, hT, by simpa [Finset.coe_image] using hxT0⟩
    choose T hT hxT using hx
    refine ⟨s.attach.biUnion (fun x => T x.1 x.2), ?_⟩
    set s' := s.attach.biUnion (fun x => T x.1 x.2) with hs'
    have hs'B : (s' : Set L.FormField) ⊆ (L.restrictSubalgebra B : Set L.FormField) := by
      intro y hy
      rw [hs', Finset.coe_biUnion] at hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, _, hy⟩ := hy
      exact hT x.1 x.2 hy
    apply Set.Subset.antisymm
    · intro y hy
      set I' : Set L.FormField := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) (s' : Set L.FormField) with hI'
      have hI'' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) I' = I' := by
        exact congrArg (fun M : Submodule (L.restrictSubalgebra A) L.FormField => (M : Set L.FormField))
          (Submodule.span_eq (Submodule.span (L.restrictSubalgebra A) (s' : Set L.FormField)))
      rw [← restrictSet_extendIdeal_eq hS hL L A hA I' hI'']
      show L.incl y ∈ (Submodule.span A (L.incl '' I') : Set K)
      have hyB : L.incl y ∈ (B : Set K) := hy
      rw [hs] at hyB
      change L.incl y ∈ Submodule.span A (s : Set K) at hyB
      refine (Submodule.span_le.mpr ?_) hyB
      intro x hxs
      refine mem_span_of_mem_integer_span_of_subset_span A _ _ ?_ x (hxT x hxs)
      rintro _ ⟨t, ht, rfl⟩
      refine Submodule.subset_span ⟨t, Submodule.subset_span ?_, rfl⟩
      rw [hs', Finset.coe_biUnion]
      simp only [Set.mem_iUnion]
      exact ⟨⟨x, hxs⟩, Finset.mem_attach _ _, ht⟩
    · intro y hy
      change y ∈ Submodule.span (L.restrictSubalgebra A) (s' : Set L.FormField) at hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hs'B hy
      | zero => exact (L.restrictSubalgebra B).zero_mem
      | add y z _ _ hy hz => exact (L.restrictSubalgebra B).add_mem hy hz
      | smul r y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact (L.restrictSubalgebra B).mul_mem (show L.incl (r : L.FormField) ∈ B from hAB r.2) hy
  · rintro ⟨s, hs⟩
    refine ⟨s.image L.incl, ?_⟩
    rw [Finset.coe_image]
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra B) := (le_of_eq hB) hx
      refine mem_span_of_mem_integer_span_of_subset_span A _ _ ?_ x (mem_integer_span_of_mem_adjoin_image L (L.restrictSubalgebra B) x h1)
      rintro _ ⟨β, hβ, rfl⟩
      have hβ' : β ∈ Submodule.span (L.restrictSubalgebra A) (s : Set L.FormField) := by
        have : β ∈ (L.restrictSubalgebra B : Set L.FormField) := hβ
        rw [hs] at this
        exact this
      clear hβ
      induction hβ' using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
        have h := Submodule.smul_mem (Submodule.span A (L.incl '' (s : Set L.FormField)))
          (⟨L.incl r, r.2⟩ : A) hy
        rwa [Subalgebra.smul_def, smul_eq_mul] at h
    · intro x hx
      change x ∈ Submodule.span A (L.incl '' (s : Set L.FormField)) at hx
      refine mem_of_mem_span_of_closed A (B : Set K) _ B.zero_mem (fun a ha b hb => B.add_mem ha hb)
        (fun r hr a ha => B.mul_mem (hAB hr) ha) ?_ x hx
      rintro _ ⟨t, ht, rfl⟩
      have : t ∈ (L.restrictSubalgebra B : Set L.FormField) := by rw [hs]; exact Submodule.subset_span ht
      exact this

theorem moduleFiniteIffFormFiniteOverSubfield : ModuleFiniteIffFormFiniteOverSubfield.{u} := moduleFiniteIffFormFinite_of_integersSplit_of_linearIndep integersSplitOverLevelIntegersOverSubfield linearIndepOverFieldFormOverSubfield

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
