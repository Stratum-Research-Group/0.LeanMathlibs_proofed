import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldOfDefinitionRange
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldInclusion
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ClosureEqTopSums
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_fieldRange_eq_of_isFieldOfDefinition (hex : FieldFormExists.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (K₀ : Subfield K) (h : Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀) : ∃ L : FunctionFieldForm g K, L.incl.fieldRange = K₀ := by
  classical
  obtain ⟨S, hS⟩ := h.fg
  have hE₀K : ∀ x ∈ g.E₀, algebraMap g.Eb K x ∈ K₀ := fun x hx => by
    rw [hS]; exact Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩)
  have hSK : ∀ x ∈ S, x ∈ K₀ := fun x hx => by
    rw [hS]; exact Subfield.subset_closure (Or.inr hx)
  have htop : IntermediateField.adjoin g.Eb (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have h2 : K₀ ≤ (IntermediateField.adjoin g.Eb (S : Set K)).toSubfield := by
      rw [hS]
      refine Subfield.closure_le.mpr ?_
      rintro z (⟨e, -, rfl⟩ | hz)
      · exact (IntermediateField.adjoin g.Eb (S : Set K)).algebraMap_mem e
      · exact IntermediateField.subset_adjoin _ _ hz
    have h1 : Subfield.closure ((K₀ : Set K) ∪ Set.range (algebraMap g.Eb K)) ≤
        (IntermediateField.adjoin g.Eb (S : Set K)).toSubfield := by
      refine Subfield.closure_le.mpr ?_
      rintro y (hy | ⟨c, rfl⟩)
      · exact h2 hy
      · exact (IntermediateField.adjoin g.Eb (S : Set K)).algebraMap_mem c
    rw [h.gen] at h1
    exact h1 (Subfield.mem_top x)
  have hess : Algebra.EssFiniteType g.Eb K := IntermediateField.fg_top_iff.mp ⟨S, htop⟩
  obtain ⟨L₁⟩ := hex kk g K hess
  obtain ⟨L₂, -, hL₂⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected L₁ S
  have hK₀L : K₀ ≤ L₂.incl.fieldRange := by
    rw [hS]
    refine Subfield.closure_le.mpr ?_
    rintro z (⟨e, he, rfl⟩ | hz)
    · obtain ⟨y, hy⟩ := L₂.exists_inclusion_eq_algebraMap_of_mem_subfield e (L₂.le he)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · exact RingHom.mem_fieldRange.mpr (hL₂ z hz)
  let E : Subfield g.Eb := K₀.comap (algebraMap g.Eb K)
  have hE0 : g.E₀ ≤ E := fun x hx => hE₀K x hx
  have hE1 : E ≤ L₂.E := fun x hx => by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hK₀L (show algebraMap g.Eb K x ∈ K₀ from hx))
    exact L₂.mem_subfield_of_inclusion_eq_algebraMap hy
  obtain ⟨L₀, hL₀⟩ := DiscreteSubfield.exists_subfield_eq_of_le_of_le L₂.toDiscreteSubfieldOver E hE0 hE1
  have hmemE : ∀ x, x ∈ L₀.E ↔ algebraMap g.Eb K x ∈ K₀ := fun x => by rw [hL₀]; exact Iff.rfl
  let ψ : L₀.E →+* K₀ := ((algebraMap g.Eb K).comp L₀.E.subtype).codRestrict K₀
    (fun c => (hmemE _).mp c.2)
  letI : Algebra L₀.E K₀ := ψ.toAlgebra
  have hfg : ∃ s : Finset K₀, IntermediateField.adjoin L₀.E (s : Set K₀) = ⊤ := by
    refine ⟨S.subtype (fun z => z ∈ K₀), eq_top_iff.mpr fun y _ => ?_⟩
    set N : IntermediateField L₀.E K₀ :=
      IntermediateField.adjoin L₀.E ((S.subtype (fun z => z ∈ K₀) : Finset K₀) : Set K₀) with hN
    let N' : Subfield K := N.toSubfield.map K₀.subtype
    have hgen : ∀ z (hz : z ∈ K₀), z ∈ S → z ∈ N' := fun z hz hzs =>
      Subfield.mem_map.mpr ⟨⟨z, hz⟩, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzs)), rfl⟩
    have hle : K₀ ≤ N' := by
      refine le_of_eq_of_le hS (Subfield.closure_le.mpr ?_)
      rintro z (⟨e, he, rfl⟩ | hz)
      · exact Subfield.mem_map.mpr ⟨algebraMap L₀.E K₀ ⟨e, L₀.le he⟩, N.algebraMap_mem _, rfl⟩
      · exact hgen z (hSK z hz) hz
    obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.mp (hle y.2)
    have : y' = y := Subtype.ext hyy
    exact this ▸ hy'
  refine ⟨{ toDiscreteSubfieldOver := L₀, FormField := K₀, instAlgebraSubfieldFormField := ψ.toAlgebra, incl := K₀.subtype, compat := fun c => rfl,
            fg := hfg, ld := ?_, gen := fun x => exists_sum_algebraMap_mul_of_closure_eq_top K₀ hE₀K h.gen x }, ?_⟩
  · rintro n f c hsum ⟨i, hi⟩
    obtain ⟨c', hc'K, hc'0, hc's⟩ := h.ld n (fun i => (f i : K)) c (fun i => (f i).2)
      (fun h0 => hi (congrFun h0 i)) (by simpa [Algebra.smul_def] using hsum)
    exact ⟨c', fun j => (hmemE _).mpr (hc'K j), Function.ne_iff.mp hc'0, by simpa [Algebra.smul_def] using hc's⟩
  · exact Subfield.ext fun x => ⟨fun hx => by obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx; exact y.2,
      fun hx => RingHom.mem_fieldRange.mpr ⟨⟨x, hx⟩, rfl⟩⟩

theorem fieldFormRangeIffIsLevel_of_fieldFormExists (hex : FieldFormExists.{u}) : FieldFormRangeIffIsLevel.{u} :=
  fun kk _ g K _ _ => ⟨fun L => isFieldOfDefinition_fieldRange g L, fun K₀ h => exists_fieldRange_eq_of_isFieldOfDefinition hex g K₀ h⟩

end Desingularization.SemistableReduction.LevelIdeals
