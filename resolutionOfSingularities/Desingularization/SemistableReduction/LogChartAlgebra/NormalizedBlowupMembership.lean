import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalizedBlowup_of_mem_spec_chart (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {S : Set K} {s : K}
    {R' : Subalgebra k K} (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hJ : ∀ R ∈ Desingularization.LogRegularModels.spec A, J R = Desingularization.LogRegularModels.spanIn R S) (hs : s ∈ S) (hs0 : s ≠ 0)
    (h : R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s)) : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ A ≤ R' := by
  have hAR' : A ≤ R' := (le_normalizedBlowupChart A S s).trans (le_of_mem_spec h)
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 h).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalize hb _) h
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have hJR := hJ R hRA
  refine ⟨⟨R, hA hRA, s, ?_, hs0, _, rfl, ?_, hd⟩, hAR'⟩
  · rw [hJR]
    exact subset_spanIn R S hs
  · refine hb.mid h (normalize_mono hb (adjoin_union_le ?_ ?_)) (normalize_le hb (adjoin_union_le hd.1 ?_) hn)
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (le_of_mem_spec hRA hx))
    · rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨x, by rw [hJR]; exact subset_spanIn R S hx, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩
      rw [hJR] at hf
      show f / s ∈ R'
      rw [div_eq_mul_inv]
      exact mul_mem_of_mem_spanIn hd.1
        (fun x hx => by rw [← div_eq_mul_inv]; exact le_of_mem_spec h (div_mem_normalizedBlowupChart A s hx)) hf

theorem exists_mem_spec_normalizedBlowupChart (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {S : Set K}
    {R' : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hJ : ∀ R ∈ Desingularization.LogRegularModels.spec A, J R = Desingularization.LogRegularModels.spanIn R S)
    (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) (hAR' : A ≤ R') : ∃ s ∈ S, s ≠ 0 ∧ R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s) := by
  obtain ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩ := h
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalize hb _) hN
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have e : R = R₀ := hv.dom_eq hW (hA hRA) hR₀ hloc hd hd₀
  subst e
  have hJR := hJ R hRA
  have hNR' := le_of_mem_spec hN
  have hjR' : ∀ f ∈ J R, f / j ∈ R' := fun f hf =>
    hNR' (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hspan : Desingularization.LogRegularModels.spanIn R' S = Desingularization.LogRegularModels.spanIn R' {j} := by
    unfold Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hxJ : x ∈ J R := by
        rw [hJR]
        exact subset_spanIn R S hx
      exact Submodule.mem_span_singleton.2
        ⟨⟨x / j, hjR' x hxJ⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact spanIn_mono hd.1 (by rw [← hJR]; exact hj)
  obtain ⟨s, hs, hs0, hss⟩ := hb.gen_of_princ hloc hj0 hspan
  have hsS : ∀ x ∈ S, x / s ∈ R' := fun x hx => div_mem_of_spanIn_eq_singleton hs0 hss hx
  have hblc : normalizedBlowupChart A S s ≤ R' := normalizedBlowupChart_le hb hAR' hn hsS
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hloc hblc
  have hn'' : IsNormal R'' := isNormal_of_mem_spec (isNormal_normalize hb _) h1
  have hB'' := le_of_mem_spec h1
  have hAR'' : A ≤ R'' := (le_normalizedBlowupChart A S s).trans hB''
  have hRR'' : R ≤ R'' := le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hRA).2 hAR'' hd.1 h2
  have hdiv : ∀ f ∈ J R, f / s ∈ R'' := fun f hf => by
    rw [hJR] at hf
    rw [div_eq_mul_inv]
    exact mul_mem_of_mem_spanIn hRR''
      (fun x hx => by rw [← div_eq_mul_inv]; exact hB'' (div_mem_normalizedBlowupChart A s hx)) hf
  have hsJ : s ∈ J R := by
    rw [hJR]
    exact subset_spanIn R S hs
  have hu : Desingularization.LogRegularModels.IsUnitIn R' (j / s) :=
    ⟨h2.1 (hdiv j hj), div_ne_zero hj0 hs0, by rw [inv_div]; exact hjR' s hsJ⟩
  have hu'' : Desingularization.LogRegularModels.IsUnitIn R'' (j / s) := isUnit_of_dominates h2 (hdiv j hj) hu
  have hsj : s / j ∈ R'' := by
    have := hu''.2.2
    rwa [inv_div] at this
  have hN'' : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ≤ R'' := by
    refine normalize_le hb (adjoin_union_le hRR'' ?_) hn''
    rintro _ ⟨f, hf, rfl⟩
    have hfj : f / j = f / s * (s / j) := by field_simp
    show f / j ∈ R''
    rw [hfj]
    exact mul_mem (hdiv f hf) hsj
  have heq := eq_of_mem_spec_of_dominates hb hN hN'' h2
  rw [heq]
  exact ⟨s, hs, hs0, h1⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
