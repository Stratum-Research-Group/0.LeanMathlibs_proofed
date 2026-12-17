import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadingData
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelSpace
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem existsModelChartInModelSpace : Desingularization.SemistableReduction.LevelSubrings.ExistsModelChartInModelSpace.{u} := by
  intro kk _ _ g K _ _ L X d A hA hAX hAL
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨A₁, hc1, hO1, hm1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsModelChartOverCurve kk g K L d.c A hA hAL
  set Γ : Set L.formField := {f | ∃ B ∈ d.s, f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.agreementLocus A₁ (d.m B)} with hΓ
  set 𝔟 : Ideal A₁ := Ideal.span {x : A₁ | (x : L.formField) ∈ Γ} with h𝔟
  have hnd : ¬ Disjoint (𝔟 : Set A₁) (d.c.unitsSubmonoid A₁ : Set A₁) := by
    intro hdis
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hSs : Desingularization.LogRegularModels.localizationAt A₁ P ∈ Desingularization.LogRegularModels.spec A₁ := ⟨P, hP, rfl⟩
    have hOS := d.c.subfieldIntegers_subset_localizationAt_of_disjoint hO1 hPd
    obtain ⟨q, hq, hSq⟩ := hm1.mem_spec_of_subfieldIntegers_subset hSs hOS
    obtain ⟨p, hp, hpq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hAL hq
    have hRX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p ∈ X := hAX ⟨p, hp, rfl⟩
    have hdn : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt A₁ P := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hAL hp, hpq, hSq]
    have hin := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormsMemModelSpace kk g K L X d _ hRX
    rw [hdn] at hin
    obtain ⟨B, hB, hSB⟩ := Set.mem_iUnion₂.1 hin
    obtain ⟨f, hf, g', hg, hUf, hUg, he⟩ := hB0.refine hc1 (d.mch B hB) hSs hSB
    have hfP : (⟨f, hf⟩ : A₁) ∈ P :=
      hle (Ideal.subset_span ⟨B, hB, hf, hUf.2.1, g', hg, hUg.2.1, he⟩)
    have h1 : (1 : A₁) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
    have hn := Desingularization.SemistableReduction.LevelSubrings.mem_nonUnits_localizationAt_of_mul_eq hP (x := f) (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ hf) (a := ⟨f, hf⟩) (b := 1) h1 hfP
      (by simp)
    exact hn.2 hUf
  obtain ⟨t, ht𝔟, htU⟩ := Set.not_disjoint_iff.1 hnd
  have hac := hB0.away_chart hc1 t.2 htU.2.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₁ t, hac.1, fun R hR => ?_, hm1.away htU.2.2⟩
  rw [hac.2] at hR
  have hRl := (hB0.spec_iff.1 hR.1).1
  have hts := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_of_mem_span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1) _ ht𝔟
  have hex : ∃ f ∈ Γ, Desingularization.LogRegularModels.IsUnitIn R f := by
    by_contra hno
    push Not at hno
    have hsub : Γ ⊆ Desingularization.LogRegularModels.nonUnits R := fun f hf => by
      obtain ⟨B, _, hfB⟩ := id hf
      exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1 hfB.1, hno f hf⟩
    have h2 : (t : L.formField) ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) := Submodule.span_mono hsub hts
    rw [hB0.nonU_add hRl] at h2
    exact h2.2 hR.2
  obtain ⟨f, ⟨B, hB, hfB⟩, hUf⟩ := hex
  exact Set.mem_biUnion hB (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_of_mem_agreementLocus hc1 (d.mch B hB) hfB hR.1 hUf)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
