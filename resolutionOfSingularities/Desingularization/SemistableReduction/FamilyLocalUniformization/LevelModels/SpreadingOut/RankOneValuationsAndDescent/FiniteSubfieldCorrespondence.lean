import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FieldOfDefinitionRange
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FieldOfDefinitionSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureEqTopSums
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_fieldRange_embedding_eq_of_isFieldOfDefinition (hex : Desingularization.SemistableReduction.LevelSubrings.ExistsForm.{u}) {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (K₀ : Subfield K) (h : Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀) : ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L.incl.fieldRange = K₀ := by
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
  obtain ⟨L₂, -, hL₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ S
  have hK₀L : K₀ ≤ L₂.incl.fieldRange := by
    rw [hS]
    refine Subfield.closure_le.mpr ?_
    rintro z (⟨e, he, rfl⟩ | hz)
    · obtain ⟨y, hy⟩ := L₂.base e (L₂.le he)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · exact RingHom.mem_fieldRange.mpr (hL₂ z hz)
  let E : IntermediateField kk g.Eb :=
    { (K₀.comap (algebraMap g.Eb K)) with
      algebraMap_mem' := fun c => hE₀K _ (g.E₀.algebraMap_mem c) }
  have hE0 : g.E₀ ≤ E := fun x hx => hE₀K x hx
  have hE1 : E ≤ L₂.E := fun x hx => by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hK₀L (show algebraMap g.Eb K x ∈ K₀ from hx))
    exact L₂.mem_subfield_of_embedding_eq_algebraMap hy
  obtain ⟨L₀, hL₀⟩ := L₂.toDiscretelyValuedSubfield.exists_subfield_eq_of_functionField_le_of_le E hE0 hE1
  have hmemE : ∀ x, x ∈ L₀.E ↔ algebraMap g.Eb K x ∈ K₀ := fun x => by rw [hL₀]; exact Iff.rfl
  let ψ : kk →+* K₀ := ((algebraMap g.Eb K).comp (algebraMap kk g.Eb)).codRestrict K₀
    (fun c => hE₀K _ (g.E₀.algebraMap_mem c))
  letI : Algebra kk K₀ := ψ.toAlgebra
  have hfg : ∃ s : Finset K₀, IntermediateField.adjoin kk (s : Set K₀) = ⊤ := by
    obtain ⟨s₀, hs₀⟩ := g.fg
    refine ⟨(s₀.image (algebraMap g.Eb K) ∪ S).subtype (fun z => z ∈ K₀), eq_top_iff.mpr fun y _ => ?_⟩
    set N : IntermediateField kk K₀ :=
      IntermediateField.adjoin kk (((s₀.image (algebraMap g.Eb K) ∪ S).subtype (fun z => z ∈ K₀) : Finset K₀) : Set K₀) with hN
    let N' : Subfield K := N.toSubfield.map K₀.subtype
    have hgen : ∀ z (hz : z ∈ K₀), z ∈ s₀.image (algebraMap g.Eb K) ∪ S → z ∈ N' := fun z hz hzs =>
      Subfield.mem_map.mpr ⟨⟨z, hz⟩, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzs)), rfl⟩
    let M : IntermediateField kk g.Eb :=
      { (N'.comap (algebraMap g.Eb K)) with
        algebraMap_mem' := fun c => Subfield.mem_map.mpr ⟨algebraMap kk K₀ c, N.algebraMap_mem c, rfl⟩ }
    have hM : g.E₀ ≤ M := by
      rw [hs₀]
      refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
      have hxE : x ∈ g.E₀ := by rw [hs₀]; exact IntermediateField.subset_adjoin _ _ hx
      exact hgen _ (hE₀K x hxE) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    have hle : K₀ ≤ N' := by
      rw [hS]
      refine Subfield.closure_le.mpr ?_
      rintro z (⟨e, he, rfl⟩ | hz)
      · exact hM he
      · exact hgen z (hSK z hz) (Finset.mem_union_right _ hz)
    obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.mp (hle y.2)
    have : y' = y := Subtype.ext hyy
    exact this ▸ hy'
  refine ⟨{ toDiscretelyValuedSubfield := L₀, formField := K₀, instAlgebraFormField := ψ.toAlgebra, incl := K₀.subtype, compat := fun c => rfl,
            base := fun x hx => ⟨⟨_, (hmemE x).mp hx⟩, rfl⟩, fg := hfg, ld := ?_, gen := fun x => Desingularization.SemistableReduction.LevelSubrings.exists_eq_sum_mul_of_closure_eq_top K₀ hE₀K h.gen x }, ?_⟩
  · rintro n f c hsum ⟨i, hi⟩
    obtain ⟨c', hc'K, hc'0, hc's⟩ := h.ld n (fun i => (f i : K)) c (fun i => (f i).2)
      (fun h0 => hi (congrFun h0 i)) (by simpa [Algebra.smul_def] using hsum)
    exact ⟨c', fun j => (hmemE _).mpr (hc'K j), Function.ne_iff.mp hc'0, by simpa [Algebra.smul_def] using hc's⟩
  · exact Subfield.ext fun x => ⟨fun hx => by obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx; exact y.2,
      fun hx => RingHom.mem_fieldRange.mpr ⟨⟨x, hx⟩, rfl⟩⟩

theorem rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm (hex : Desingularization.SemistableReduction.LevelSubrings.ExistsForm.{u}) : Desingularization.SemistableReduction.LevelSubrings.RangeEmbeddingIsFiniteSubfieldCorrespondence.{u} :=
  fun kk _ g K _ _ => ⟨fun L => Desingularization.SemistableReduction.LevelSubrings.isFieldOfDefinition_fieldRange_embedding g L, fun K₀ h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fieldRange_embedding_eq_of_isFieldOfDefinition hex g K₀ h⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
