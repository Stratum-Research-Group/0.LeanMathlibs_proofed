import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DominatingValuationSubalgebra
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def agreementLocus {F : Type u} [Field F] [Algebra kk F] (A' B' : Subalgebra kk F) : Set F :=
  {f | f ∈ A' ∧ f ≠ 0 ∧ ∃ g' ∈ B', g' ≠ 0 ∧ Desingularization.SemistableReduction.BirationalAlgebra.away A' f = Desingularization.SemistableReduction.BirationalAlgebra.away B' g'}

theorem mem_spec_of_mem_agreementLocus {F : Type u} [Field F] [Algebra kk F] {A' B' R : Subalgebra kk F} (hA : Desingularization.LogRegularModels.IsAffineChart A') (hB : Desingularization.LogRegularModels.IsAffineChart B')
    {f : F} (hf : f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.agreementLocus A' B') (hR : R ∈ Desingularization.LogRegularModels.spec A') (hU : Desingularization.LogRegularModels.IsUnitIn R f) : R ∈ Desingularization.LogRegularModels.spec B' := by
  obtain ⟨hfA, hf0, g', hg, hg0, he⟩ := hf
  have h1 : R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' f) := by
    rw [((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).away_chart hA hfA hf0).2]; exact ⟨hR, hU⟩
  rw [he, ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).away_chart hB hg hg0).2] at h1
  exact h1.1

def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.PointedAffineCurve.unitsSubmonoid {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (c : L.PointedAffineCurve) (C : Subalgebra kk L.formField) : Submonoid C where
  carrier := {x | (x : L.formField) ∈ c.Oc ∧ (x : L.formField) ≠ 0 ∧ (x : L.formField)⁻¹ ∈ L.subfieldIntegers}
  mul_mem' := fun {a b} ha hb => ⟨by push_cast; exact mul_mem ha.1 hb.1, by push_cast; exact mul_ne_zero ha.2.1 hb.2.1,
    by push_cast; rw [mul_inv]; exact L.mul_mem_subfieldIntegers ha.2.2 hb.2.2⟩
  one_mem' := ⟨by push_cast; exact one_mem _, by push_cast; exact one_ne_zero, by push_cast; rw [inv_one]; exact L.one_mem_subfieldIntegers⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.PointedAffineCurve.subfieldIntegers_subset_localizationAt_of_disjoint {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (c : L.PointedAffineCurve) {C : Subalgebra kk L.formField} (hC : c.Oc ≤ C) {P : Ideal C}
    (hd : Disjoint (P : Set C) (c.unitsSubmonoid C : Set C)) : L.subfieldIntegers ⊆ (Desingularization.LogRegularModels.localizationAt C P : Set L.formField) := by
  intro y hy
  obtain ⟨a, ha, u, hu, hu0, hui, rfl⟩ := c.frac y hy
  rw [div_eq_mul_inv]
  refine mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ (hC ha)) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem (b := (⟨u, hC hu⟩ : C)) fun hm => ?_)
  exact Set.disjoint_left.1 hd hm ⟨hu, hu0, hui⟩

theorem mem_spanIn_of_mem_span {F : Type u} [Field F] [Algebra kk F] {C O : Subalgebra kk F} (h : C ≤ O) (Γ : Set F) {t : C}
    (ht : t ∈ Ideal.span {x : C | (x : F) ∈ Γ}) : (t : F) ∈ Desingularization.LogRegularModels.spanIn O Γ := by
  have ht' : t ∈ Submodule.span C {x : C | (x : F) ∈ Γ} := ht
  clear ht
  show (t : F) ∈ Submodule.span O Γ
  induction ht' using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : O) hx

theorem exists_mem_coordinateRing_separating_charts (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : L.PointedAffineCurve) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X)
    {A B : Subalgebra g.vE.integer K} (hA : A.FG) (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X)
    (hB : B.FG) (hBL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B) (hBX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B ⊆ X) {A' B' : Subalgebra kk L.formField}
    (hcA : Desingularization.LogRegularModels.IsAffineChart A') (hcB : Desingularization.LogRegularModels.IsAffineChart B')
    (hmA : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A') (hmB : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra B) B') (hOA : c.Oc ≤ A') (hOB : c.Oc ≤ B') :
    ∃ t ∈ c.Oc, t ≠ 0 ∧ t⁻¹ ∈ L.subfieldIntegers ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A', ∀ R' ∈ Desingularization.LogRegularModels.spec B', ∀ O : Subalgebra kk L.formField,
      (∀ x : L.formField, x ∈ O ∨ x⁻¹ ∈ O) → Desingularization.LogRegularModels.Dominates O R → Desingularization.LogRegularModels.Dominates O R' → t⁻¹ ∈ O → R = R' := by
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  set C : Subalgebra kk L.formField := A' ⊔ B' with hC
  have hAC : A' ≤ C := le_sup_left
  have hBC : B' ≤ C := le_sup_right
  set 𝔞 : Ideal C := Ideal.span {x : C | (x : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.agreementLocus A' B'} with h𝔞
  have hnd : ¬ Disjoint (𝔞 : Set C) (c.unitsSubmonoid C : Set C) := by
    intro hdis
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hSs : Desingularization.LogRegularModels.localizationAt C P ∈ Desingularization.LogRegularModels.spec C := ⟨P, hP, rfl⟩
    have hS := (hB0.spec_iff.1 hSs).1
    have hOS := c.subfieldIntegers_subset_localizationAt_of_disjoint (hOA.trans hAC) hPd
    obtain ⟨R, ⟨hR, hdR⟩, -⟩ := hB0.centre hS (hAC.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hSs))
    obtain ⟨R', ⟨hR', hdR'⟩, -⟩ := hB0.centre hS (hBC.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hSs))
    have hRR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_of_dominates_of_subfieldIntegers_subset L c hX hA hAL hAX hB hBL hBX hmA hmB hOA hOB hS hOS hR hR' hdR hdR'
    subst hRR
    obtain ⟨f, hf, g', hg, hUf, hUg, he⟩ := hB0.refine hcA hcB hR hR'
    have hfP : (⟨f, hAC hf⟩ : C) ∈ P := hle (Ideal.subset_span ⟨hf, hUf.2.1, g', hg, hUg.2.1, he⟩)
    have h1 : (1 : C) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
    have hn := Desingularization.SemistableReduction.LevelSubrings.mem_nonUnits_localizationAt_of_mul_eq hP (x := f) (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ (hAC hf)) (a := ⟨f, hAC hf⟩) (b := 1) h1 hfP (by simp)
    exact hn.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_of_dominates hdR hUf.1).1 hUf)
  obtain ⟨t, ht𝔞, htU⟩ := Set.not_disjoint_iff.1 hnd
  refine ⟨t, htU.1, htU.2.1, htU.2.2, fun R hR R' hR' O hO hd hd' hti => ?_⟩
  have hOl := (hB0.val hO).1
  have hCO : C ≤ O := sup_le ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR).trans hd.1) ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR').trans hd'.1)
  have hts := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_of_mem_span hCO _ ht𝔞
  have hex : ∃ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.agreementLocus A' B', Desingularization.LogRegularModels.IsUnitIn O f := by
    by_contra hno
    push Not at hno
    have hsub : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.agreementLocus A' B' ⊆ Desingularization.LogRegularModels.nonUnits O := fun f hf => ⟨hCO (hAC hf.1), hno f hf⟩
    have h2 : (t : L.formField) ∈ Desingularization.LogRegularModels.spanIn O (Desingularization.LogRegularModels.nonUnits O) := Submodule.span_mono hsub hts
    rw [hB0.nonU_add hOl] at h2
    exact h2.2 ⟨h2.1, htU.2.1, hti⟩
  obtain ⟨f, hf, hUf⟩ := hex
  have hRB := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_of_mem_agreementLocus hcA hcB hf hR ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_of_dominates hd (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR hf.1)).2 hUf)
  exact (hB0.centre hOl (hBC.trans hCO)).unique ⟨hRB, hd⟩ ⟨hR', hd'⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
