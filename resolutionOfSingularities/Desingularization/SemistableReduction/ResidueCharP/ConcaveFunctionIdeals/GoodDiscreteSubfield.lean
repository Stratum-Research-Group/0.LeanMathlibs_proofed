import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GoodDiscreteSubfieldOnChart
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem subfield_mono {L L' : FunctionFieldForm g K} (h : L ≤ L') : L.E ≤ L'.E :=
  (show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).1

theorem good_discreteSubfield_mono {L L' : FunctionFieldForm g K} (h : L ≤ L') {R : Subalgebra g.vE.integer K} (hG : HasLogCoordOfLevel L R) : HasLogCoordOfLevel L' R := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hG
  exact ⟨C, fun a => mem_range_inclusion_mono h (h1 a), fun a => mem_range_inclusion_mono h (h2 a),
    fun a => mem_range_inclusion_mono h (h3 a), fun s a => subfield_mono h (h4 s a)⟩

theorem exists_subfield_containing_elements (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) (T : Finset K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ Set.range L'.incl := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, y, hy⟩ := (hDir kk g K).2.1 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mem_range_inclusion_mono h3 (h2 x hx)

theorem constants_mem_subfield (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) (T : Finset g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ L'.E := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, hy⟩ := (hDir kk g K).2.2 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy
    · exact subfield_mono h3 (h2 x hx)

theorem exists_good_discreteSubfield (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) :
    ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ HasLogCoordOfLevel L' R := by
  classical
  obtain ⟨C⟩ := hG
  obtain ⟨L', h1, h2⟩ := exists_subfield_containing_elements hDir L
    (Finset.univ.image (fun i => (C.e i : K)) ∪ Finset.univ.image C.y ∪ Finset.univ.image C.W)
  obtain ⟨L'', h3, h4⟩ := constants_mem_subfield hDir L'
    (Finset.univ.image (fun q : Fin C.m × Fin C.r => (C.t q.1 q.2 : g.Eb)))
  refine ⟨L'', le_trans h1 h3, C, fun a => mem_range_inclusion_mono h3 (h2 _ ?_),
    fun a => mem_range_inclusion_mono h3 (h2 _ ?_), fun a => mem_range_inclusion_mono h3 (h2 _ ?_),
    fun s a => h4 _ (Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)

theorem subfield_le_of_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end

end Desingularization.SemistableReduction.LevelIdeals
