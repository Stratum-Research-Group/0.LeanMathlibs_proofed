import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationAndDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart (hb : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {A : Subalgebra vk.integer K} {S : Set K} {s : K}
    {R' : Subalgebra vk.integer K} (hA : spec A ⊆ W) (hJ : ∀ R ∈ spec A, J R = span R S) (hs : s ∈ S) (hs0 : s ≠ 0)
    (h : R' ∈ spec (normalizedBlowupChart A S s)) : R' ∈ normalizedBlowup W J ∧ A ≤ R' := by
  have hAR' : A ≤ R' := (le_normalizedBlowupChart A S s).trans (le_of_mem_spec h)
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 h).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalization hb _) h
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have hJR := hJ R hRA
  refine ⟨⟨R, hA hRA, s, ?_, hs0, _, rfl, ?_, hd⟩, hAR'⟩
  · rw [hJR]; exact subset_span R S hs
  · refine hb.mid h (normalization_mono hb (adjoin_union_le ?_ ?_)) (normalization_le hb (adjoin_union_le hd.1 ?_) hn)
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (le_of_mem_spec hRA hx))
    · rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨x, by rw [hJR]; exact subset_span R S hx, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩
      rw [hJR] at hf; show f / s ∈ R'; rw [div_eq_mul_inv]
      exact mul_mem_of_mem_span hd.1 (fun x hx => by rw [← div_eq_mul_inv]; exact le_of_mem_spec h (div_mem_normalizedBlowupChart A s hx)) hf

theorem exists_mem_spec_normalizedBlowupChart_of_mem (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {A : Subalgebra vk.integer K} {S : Set K}
    {R' : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hA : spec A ⊆ W) (hJ : ∀ R ∈ spec A, J R = span R S)
    (h : R' ∈ normalizedBlowup W J) (hAR' : A ≤ R') : ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s) := by
  obtain ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩ := h
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalization hb _) hN
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have e : R = R₀ := hv.dom_eq hW (hA hRA) hR₀ hloc hd hd₀
  subst e
  have hJR := hJ R hRA
  have hNR' := le_of_mem_spec hN
  have hjR' : ∀ f ∈ J R, f / j ∈ R' := fun f hf =>
    hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hspan : span R' S = span R' {j} := by
    unfold span; congr 1
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx
      have hxJ : x ∈ J R := by rw [hJR]; exact subset_span R S hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x / j, hjR' x hxJ⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact span_mono hd.1 (by rw [← hJR]; exact hj)
  obtain ⟨s, hs, hs0, hss⟩ := hb.gen_of_princ hloc hj0 hspan
  have hsS : ∀ x ∈ S, x / s ∈ R' := fun x hx => div_mem_of_span_eq_span_singleton hs0 hss hx
  have hblc : normalizedBlowupChart A S s ≤ R' := normalizedBlowupChart_le hb hAR' hn hsS
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hloc hblc
  have hn'' : IsNormal R'' := isNormal_of_mem_spec (isNormal_normalization hb _) h1
  have hB'' := le_of_mem_spec h1
  have hAR'' : A ≤ R'' := (le_normalizedBlowupChart A S s).trans hB''
  have hRR'' : R ≤ R'' := le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hRA).2 hAR'' hd.1 h2
  have hdiv : ∀ f ∈ J R, f / s ∈ R'' := fun f hf => by
    rw [hJR] at hf; rw [div_eq_mul_inv]
    exact mul_mem_of_mem_span hRR'' (fun x hx => by rw [← div_eq_mul_inv]; exact hB'' (div_mem_normalizedBlowupChart A s hx)) hf
  have hsJ : s ∈ J R := by rw [hJR]; exact subset_span R S hs
  have hu : IsUnitIn R' (j / s) := ⟨h2.1 (hdiv j hj), div_ne_zero hj0 hs0, by rw [inv_div]; exact hjR' s hsJ⟩
  have hu'' : IsUnitIn R'' (j / s) := isUnitIn_of_dominates h2 (hdiv j hj) hu
  have hsj : s / j ∈ R'' := by have := hu''.2.2; rwa [inv_div] at this
  have hN'' : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' J R)) ≤ R'' := by
    refine normalization_le hb (adjoin_union_le hRR'' ?_) hn''
    rintro _ ⟨f, hf, rfl⟩
    have : f / j = f / s * (s / j) := by field_simp
    show f / j ∈ R''; rw [this]; exact mul_mem (hdiv f hf) hsj
  have := eq_of_mem_spec_of_dominates hb hN hN'' h2
  rw [this]; exact ⟨s, hs, hs0, h1⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
