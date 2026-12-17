import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelImageSubfieldChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K TargetResidueField : Type u} [Field K] [Algebra g.Eb K] [Field TargetResidueField] [Algebra g.Eb TargetResidueField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

noncomputable def levelImageSubfieldMap (L : FunctionFieldForm g K) (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (hρ : Function.Surjective ρ) :
    L.E →+* levelImageSubfield L hp ρ hρ :=
  ((algebraMap g.Eb TargetResidueField).comp L.E.subtype).codRestrict (levelImageSubfield L hp ρ hρ)
    (fun c => algebraMap_mem_levelImageSubfield L hp ρ hρ _ c.2)

open Classical in
noncomputable def localizationMapExtendByZero (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (a : K) : TargetResidueField :=
  if h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p then ρ ⟨a, h⟩ else 0

theorem localizationMapExtendByZero_of_mem (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) {a : K} (h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : localizationMapExtendByZero ρ a = ρ ⟨a, h⟩ :=
  dif_pos h

theorem levelImageSubfield_fg (L : FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.FormField, L.incl y = x) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (hρ : Function.Surjective ρ) :
    letI := (levelImageSubfieldMap L hp ρ hρ).toAlgebra
    ∃ s : Finset (levelImageSubfield L hp ρ hρ), IntermediateField.adjoin L.E (s : Set (levelImageSubfield L hp ρ hρ)) = ⊤ := by
  letI := (levelImageSubfieldMap L hp ρ hρ).toAlgebra
  classical
  set G : Finset TargetResidueField := σ.image (localizationMapExtendByZero ρ) with hG
  refine ⟨G.subtype (fun z => z ∈ levelImageSubfield L hp ρ hρ), eq_top_iff.mpr fun y _ => ?_⟩
  set N : IntermediateField L.E (levelImageSubfield L hp ρ hρ) := IntermediateField.adjoin L.E ((G.subtype (fun z => z ∈ levelImageSubfield L hp ρ hρ) : Finset (levelImageSubfield L hp ρ hρ)) : Set (levelImageSubfield L hp ρ hρ)) with hN
  let N' : Subfield TargetResidueField := N.toSubfield.map (levelImageSubfield L hp ρ hρ).subtype
  have hgen : ∀ z (hz : z ∈ levelImageSubfield L hp ρ hρ), z ∈ G → z ∈ N' := fun z hz hzG =>
    Subfield.mem_map.mpr ⟨⟨z, hz⟩, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzG)), rfl⟩
  have hM : ∀ x ∈ L.E, algebraMap g.Eb TargetResidueField x ∈ N' := fun x hx =>
    Subfield.mem_map.mpr ⟨algebraMap L.E (levelImageSubfield L hp ρ hρ) ⟨x, hx⟩, N.algebraMap_mem _, rfl⟩
  have hle : levelImageSubfield L hp ρ hρ ≤ N' := by
    refine levelImageSubfield_le L σ hσ hL hp ρ hρ N' hM fun a ha h => ?_
    obtain ⟨y, hy⟩ := hL a ha
    have hmem : ρ ⟨a, h⟩ ∈ levelImageSubfield L hp ρ hρ := ⟨⟨y, show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p by rw [hy]; exact h⟩, by
      show ρ _ = ρ _
      congr 1
      exact Subtype.ext hy⟩
    exact hgen _ hmem (Finset.mem_image.mpr ⟨a, ha, localizationMapExtendByZero_of_mem ρ h⟩)
  obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.mp (hle y.2)
  have : y' = y := Subtype.ext hyy
  exact this ▸ hy'

end

theorem fieldFormOfResidueQuotient : FieldFormOfResidueQuotient.{u} := by
  intro kk _ g K TargetResidueField _ _ _ _ L₀ A p hFG hp ρ hρ
  classical
  obtain ⟨σ, hσ⟩ := hFG
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hσR : ∀ a ∈ σ, a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => hAR (hσ ▸ Algebra.subset_adjoin (Finset.mem_coe.mpr ha))
  obtain ⟨Lb, hLb0, hLb⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected L₀ σ
  have htop : IntermediateField.adjoin g.Eb ((σ.image (localizationMapExtendByZero ρ) : Finset TargetResidueField) : Set TargetResidueField) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    set J := IntermediateField.adjoin g.Eb ((σ.image (localizationMapExtendByZero ρ) : Finset TargetResidueField) : Set TargetResidueField) with hJ
    have h1 : levelImageSubfield Lb hp ρ hρ ≤ J.toSubfield :=
      levelImageSubfield_le Lb σ hσ hLb hp ρ hρ J.toSubfield (fun x _ => J.algebraMap_mem x) fun a ha h =>
        IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, localizationMapExtendByZero_of_mem ρ h⟩))
    have h2 : Subfield.closure ((levelImageSubfield Lb hp ρ hρ : Set TargetResidueField) ∪ Set.range (algebraMap g.Eb TargetResidueField)) ≤ J.toSubfield := by
      refine Subfield.closure_le.mpr ?_
      rintro y (hy | ⟨c, rfl⟩)
      · exact h1 hy
      · exact J.algebraMap_mem c
    rw [closure_levelImageSubfield_union_range_eq_top Lb (isChartDefinedOverForm_of_adjoin_eq Lb σ hσ hLb).1 hp ρ hρ] at h2
    exact h2 (Subfield.mem_top z)
  have hess : Algebra.EssFiniteType g.Eb TargetResidueField := IntermediateField.fg_top_iff.mp ⟨_, htop⟩
  obtain ⟨LT₀⟩ := fieldFormExists kk g TargetResidueField hess
  obtain ⟨LT₁, -, hLT₁⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected LT₀ (σ.image (localizationMapExtendByZero ρ))
  obtain ⟨sT, hsT⟩ := LT₁.fin
  obtain ⟨L₁, hL₁b, hL₁⟩ := exists_le_forall_mem_subfield (fun L L' h => L.exists_le_with_subfield_eq L' h) Lb sT
  have hE1 : LT₁.E ≤ L₁.E := by
    rw [hsT]
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact L₁.le hx
    · exact hL₁ x hx
  refine ⟨L₁, hLb0.trans hL₁b, fun L hL => ?_⟩
  have hLσ : ∀ x ∈ σ, ∃ y : L.FormField, L.incl y = x := fun x hx => by
    obtain ⟨y, hy⟩ := hLb x hx
    exact RingHom.mem_fieldRange.mp ((hL₁b.trans hL).2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩))
  obtain ⟨LT', hLT'E, hLT'⟩ := LT₁.exists_le_with_subfield_eq L.toDiscreteSubfieldOver (hE1.trans hL.1)
  have hsub : levelImageSubfield L hp ρ hρ ≤ LT'.incl.fieldRange := by
    refine levelImageSubfield_le L σ hσ hLσ hp ρ hρ _ (fun x hx => ?_) fun a ha h => ?_
    · obtain ⟨y, hy⟩ := LT'.exists_inclusion_eq_algebraMap_of_mem_subfield x (by rw [hLT'E]; exact hx)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := hLT₁ _ (Finset.mem_image.mpr ⟨a, ha, localizationMapExtendByZero_of_mem ρ h⟩)
      exact hLT'.2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  refine ⟨{ toDiscreteSubfieldOver := L.toDiscreteSubfieldOver, FormField := levelImageSubfield L hp ρ hρ, instAlgebraSubfieldFormField := (levelImageSubfieldMap L hp ρ hρ).toAlgebra, incl := (levelImageSubfield L hp ρ hρ).subtype,
            compat := fun c => rfl,
            fg := levelImageSubfield_fg L σ hσ hLσ hp ρ hρ, ld := ?_,
            gen := fun x => exists_sum_algebraMap_mul_of_closure_eq_top (levelImageSubfield L hp ρ hρ) (fun x hx => algebraMap_mem_levelImageSubfield L hp ρ hρ x (L.le hx))
              (closure_levelImageSubfield_union_range_eq_top L (isChartDefinedOverForm_of_adjoin_eq L σ hσ hLσ).1 hp ρ hρ) x }, rfl, rfl, fun z => ?_⟩
  · intro n f c hsum hne
    choose f' hf' using fun i => RingHom.mem_fieldRange.mp (hsub (f i).2)
    obtain ⟨e, heE, hne', he⟩ := LT'.ld n f' c (by rw [← hsum]; exact Finset.sum_congr rfl fun i _ => by rw [hf']; rfl) hne
    exact ⟨e, fun i => by rw [← hLT'E]; exact heE i, hne', by rw [← he]; exact Finset.sum_congr rfl fun i _ => by rw [hf']; rfl⟩
  · constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro h
      exact ⟨⟨z, h⟩, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
