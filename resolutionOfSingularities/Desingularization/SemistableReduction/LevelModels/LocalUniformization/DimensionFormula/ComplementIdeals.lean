import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousAwayCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem complementIdeal_eq_radical_span (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {V W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {A : Subalgebra vk.integer K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) {T : Set K} (hT : ∀ h ∈ T, h ∈ A ∧ spec (away A h) ⊆ V)
    (hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ T, IsUnitIn R' h) {R : Subalgebra vk.integer K} (hR : R ∈ spec A) :
    {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'} = radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) := by
  have hRW : R ∈ W := hAW hR
  have hTA : T ⊆ A := fun h hh => (hT h hh).1
  have hTR : T ⊆ R := fun h hh => le_of_mem_spec hR (hTA hh)
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    refine ⟨hfR, ?_⟩
    have hrad : (⟨f, hfR⟩ : R) ∈ (spanIdeal R T).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hP1, hP⟩
      have hR'spec : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
      obtain ⟨hR'W, hRR'⟩ := (hV.gen hW hRW).1 hR'spec
      by_contra hfP
      have hR'V : localizationAt R P ∈ V := by
        by_contra hnV
        exact (hf _ hR'W hRR' hnV).2 (isUnitIn_localizationAt hfP)
      obtain ⟨h, hhT, hhU⟩ := hcov _ (hB.trans hR hR'spec) hR'V
      exact not_mem_of_isUnitIn_localizationAt hP (c := ⟨h, hTR hhT⟩) hhU
        (hP1 (Ideal.subset_span (show ((⟨h, hTR hhT⟩ : R) : K) ∈ T from hhT)))
    obtain ⟨n, hn⟩ := hrad
    exact ⟨n, by rw [span_span]; simpa using (coe_mem_span_iff_mem_spanIdeal hTR).2 hn⟩
  · rintro f ⟨hfR, n, hn⟩
    rw [span_span] at hn
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ⟨hRR' hfR, fun hU => ?_⟩⟩
    have hR'spec : R' ∈ spec R := (hV.gen hW hRW).2 ⟨hR'W, hRR'⟩
    have hR'A : R' ∈ spec A := hB.trans hR hR'spec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hUn : IsUnitIn R' (f ^ n) :=
      ⟨pow_mem hU.1 n, pow_ne_zero n hU.2.1, by rw [← inv_pow]; exact pow_mem hU.2.2 n⟩
    have hn' : f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T := span_subset_span_of_le_of_subset hRR' (subset_span R' T) hn
    by_cases hex : ∃ h ∈ T, IsUnitIn R' h
    · obtain ⟨h, hhT, hhU⟩ := hex
      have hsp := (hB.away_chart hA (hTA hhT) hhU.2.1).2
      have : R' ∈ spec (away A h) := by rw [hsp]; exact ⟨hR'A, hhU⟩
      exact hR'V ((hT h hhT).2 this)
    · push Not at hex
      have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T ⊆ nonunitsIn R' := by
        rw [← hB.nonU_add hloc]
        exact span_subset_span_of_le_of_subset le_rfl fun h hh => subset_span _ _ ⟨hRR' (hTR hh), hex h hh⟩
      exact (hsub hn').2 hUn

theorem exists_isUnitIn_not_isUnitIn_of_not_le (hB : SpecLocalizationProperties vk) {A R ξ : Subalgebra vk.integer K} (hAξ : A ≤ ξ) (hR : R ∈ spec A) (hnot : ¬ R ≤ ξ) :
    ∃ a ∈ A, ¬ IsUnitIn ξ a ∧ IsUnitIn R a := by
  by_contra hc
  push Not at hc
  apply hnot
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 x hx
  have hbξ : IsUnitIn ξ b := by
    by_contra hnb; exact hc b hb hnb hbU
  rw [div_eq_mul_inv]
  exact mul_mem (hAξ ha) hbξ.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
