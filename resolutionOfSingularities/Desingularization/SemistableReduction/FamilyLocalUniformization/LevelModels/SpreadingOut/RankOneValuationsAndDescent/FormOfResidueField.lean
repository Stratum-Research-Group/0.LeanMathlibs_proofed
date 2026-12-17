import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ImageSubfieldChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

noncomputable def baseFieldToImage (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ) :
    kk →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ :=
  ((algebraMap g.Eb ResField).comp (algebraMap kk g.Eb)).codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ)
    (fun c => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_imageSubfield L hp ρ hρ _ (L.E.algebraMap_mem c))

open Classical in
noncomputable def extendByZero (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (a : K) : ResField :=
  if h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p then ρ ⟨a, h⟩ else 0

theorem extendByZero_eq_of_mem (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) {a : K} (h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero ρ a = ρ ⟨a, h⟩ :=
  dif_pos h

theorem imageSubfield_fg (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.formField, L.incl y = x) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ) :
    letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFieldToImage L hp ρ hρ).toAlgebra
    ∃ s : Finset (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ), IntermediateField.adjoin kk (s : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ)) = ⊤ := by
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFieldToImage L hp ρ hρ).toAlgebra
  classical
  obtain ⟨s₀, hs₀⟩ := g.fg
  obtain ⟨sE, hsE⟩ := L.fin
  set G : Finset ResField := (s₀ ∪ sE).image (algebraMap g.Eb ResField) ∪ σ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero ρ) with hG
  refine ⟨G.subtype (fun z => z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ), eq_top_iff.mpr fun y _ => ?_⟩
  set N : IntermediateField kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ) := IntermediateField.adjoin kk ((G.subtype (fun z => z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ) : Finset (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ)) : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ)) with hN
  let N' : Subfield ResField := N.toSubfield.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ).subtype
  have hgen : ∀ z (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ), z ∈ G → z ∈ N' := fun z hz hzG =>
    Subfield.mem_map.mpr ⟨⟨z, hz⟩, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzG)), rfl⟩
  let M : IntermediateField kk g.Eb :=
    { (N'.comap (algebraMap g.Eb ResField)) with
      algebraMap_mem' := fun c => Subfield.mem_map.mpr ⟨algebraMap kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ) c, N.algebraMap_mem c, rfl⟩ }
  have hs₀E : ∀ x ∈ s₀, x ∈ L.E := fun x hx => L.le (by rw [hs₀]; exact IntermediateField.subset_adjoin _ _ hx)
  have hsEE : ∀ x ∈ sE, x ∈ L.E := fun x hx => by rw [hsE]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
  have hM0 : g.E₀ ≤ M := by
    rw [hs₀]
    refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
    exact hgen _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_imageSubfield L hp ρ hρ x (hs₀E x hx))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)))
  have hM : L.E ≤ M := by
    rw [hsE]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (hx | hx)
    · exact hM0 hx
    · exact hgen _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_imageSubfield L hp ρ hρ x (hsEE x hx))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx)))
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ ≤ N' := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield_le_of_forall_mem L σ hσ hL hp ρ hρ N' (fun x hx => hM hx) fun a ha h => ?_
    obtain ⟨y, hy⟩ := hL a ha
    have hmem : ρ ⟨a, h⟩ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ := ⟨⟨y, show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p by rw [hy]; exact h⟩, by
      show ρ _ = ρ _
      congr 1
      exact Subtype.ext hy⟩
    exact hgen _ hmem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero_eq_of_mem ρ h⟩))
  obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.mp (hle y.2)
  have : y' = y := Subtype.ext hyy
  exact this ▸ hy'

end

theorem exists_form_of_residueField : Desingularization.SemistableReduction.LevelSubrings.ExistsFormOfResidueField.{u} := by
  intro kk _ g K ResField _ _ _ _ L₀ A p hFG hp ρ hρ
  classical
  obtain ⟨σ, hσ⟩ := hFG
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hσR : ∀ a ∈ σ, a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => hAR (hσ ▸ Algebra.subset_adjoin (Finset.mem_coe.mpr ha))
  obtain ⟨Lb, hLb0, hLb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ σ
  have htop : IntermediateField.adjoin g.Eb ((σ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero ρ) : Finset ResField) : Set ResField) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    set J := IntermediateField.adjoin g.Eb ((σ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero ρ) : Finset ResField) : Set ResField) with hJ
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield Lb hp ρ hρ ≤ J.toSubfield :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield_le_of_forall_mem Lb σ hσ hLb hp ρ hρ J.toSubfield (fun x _ => J.algebraMap_mem x) fun a ha h =>
        IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero_eq_of_mem ρ h⟩))
    have h2 : Subfield.closure ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield Lb hp ρ hρ : Set ResField) ∪ Set.range (algebraMap g.Eb ResField)) ≤ J.toSubfield := by
      refine Subfield.closure_le.mpr ?_
      rintro y (hy | ⟨c, rfl⟩)
      · exact h1 hy
      · exact J.algebraMap_mem c
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closure_imageSubfield_union_range_algebraMap_eq_top Lb (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isChartDefinedOver_and_comapSubalgebra_eq_adjoin Lb σ hσ hLb).1 hp ρ hρ] at h2
    exact h2 (Subfield.mem_top z)
  have hess : Algebra.EssFiniteType g.Eb ResField := IntermediateField.fg_top_iff.mp ⟨_, htop⟩
  obtain ⟨LT₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g ResField hess
  obtain ⟨LT₁, -, hLT₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected LT₀ (σ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero ρ))
  obtain ⟨sT, hsT⟩ := LT₁.fin
  obtain ⟨L₁, hL₁b, hL₁⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_le_form_finset_subset_subfield (fun L L' h => L.exists_le_subfield_eq L' h) Lb sT
  have hE1 : LT₁.E ≤ L₁.E := by
    rw [hsT]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (hx | hx)
    · exact L₁.le hx
    · exact hL₁ x hx
  refine ⟨L₁, hLb0.trans hL₁b, fun L hL => ?_⟩
  have hLσ : ∀ x ∈ σ, ∃ y : L.formField, L.incl y = x := fun x hx => by
    obtain ⟨y, hy⟩ := hLb x hx
    exact RingHom.mem_fieldRange.mp ((hL₁b.trans hL).2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩))
  obtain ⟨LT', hLT'E, hLT'⟩ := LT₁.exists_le_subfield_eq L.toDiscretelyValuedSubfield (hE1.trans hL.1)
  have hsub : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ ≤ LT'.incl.fieldRange := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield_le_of_forall_mem L σ hσ hLσ hp ρ hρ _ (fun x hx => ?_) fun a ha h => ?_
    · obtain ⟨y, hy⟩ := LT'.base x (by rw [hLT'E]; exact hx)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := hLT₁ _ (Finset.mem_image.mpr ⟨a, ha, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendByZero_eq_of_mem ρ h⟩)
      exact hLT'.2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  refine ⟨{ toDiscretelyValuedSubfield := L.toDiscretelyValuedSubfield, formField := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ, instAlgebraFormField := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFieldToImage L hp ρ hρ).toAlgebra, incl := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ).subtype,
            compat := fun c => rfl, base := fun x hx => ⟨⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_imageSubfield L hp ρ hρ x hx⟩, rfl⟩,
            fg := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield_fg L σ hσ hLσ hp ρ hρ, ld := ?_,
            gen := fun x => Desingularization.SemistableReduction.LevelSubrings.exists_eq_sum_mul_of_closure_eq_top (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ) (fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_imageSubfield L hp ρ hρ x (L.le hx))
              (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closure_imageSubfield_union_range_algebraMap_eq_top L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isChartDefinedOver_and_comapSubalgebra_eq_adjoin L σ hσ hLσ).1 hp ρ hρ) x }, rfl, rfl, fun z => ?_⟩
  · intro n f c hsum hne
    choose f' hf' using fun i => RingHom.mem_fieldRange.mp (hsub (f i).2)
    obtain ⟨e, heE, hne', he⟩ := LT'.ld n f' c (by rw [← hsum]; exact Finset.sum_congr rfl fun i _ => by rw [hf']; rfl) hne
    exact ⟨e, fun i => by rw [← hLT'E]; exact heE i, hne', by rw [← he]; exact Finset.sum_congr rfl fun i _ => by rw [hf']; rfl⟩
  · constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro h
      exact ⟨⟨z, h⟩, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
