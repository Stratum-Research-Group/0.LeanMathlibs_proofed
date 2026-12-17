import Desingularization.SemistableReduction.LogChartAlgebra.AwayProducts
namespace Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isU_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem setOf_mem_nonU_outside_eq_rad_spanIn (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAW : Desingularization.LogRegularModels.spec A ⊆ W) {T : Set K} (hT : ∀ h ∈ T, h ∈ A ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V)
    (hcov : ∀ R' ∈ Desingularization.LogRegularModels.spec A, R' ∈ V → ∃ h ∈ T, Desingularization.LogRegularModels.IsUnitIn R' h) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) :
    {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ Desingularization.LogRegularModels.nonUnits R'} = Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T) := by
  have hRW : R ∈ W := hAW hR
  have hTA : T ⊆ A := fun h hh => (hT h hh).1
  have hTR : T ⊆ R := fun h hh => le_of_mem_spec hR (hTA hh)
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    refine ⟨hfR, ?_⟩
    have hrad : (⟨f, hfR⟩ : R) ∈ (idealSpan R T).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hP1, hP⟩
      have hR'spec : Desingularization.LogRegularModels.localizationAt R P ∈ Desingularization.LogRegularModels.spec R := ⟨P, hP, rfl⟩
      obtain ⟨hR'W, hRR'⟩ := (hV.gen hW hRW).1 hR'spec
      by_contra hfP
      have hR'V : Desingularization.LogRegularModels.localizationAt R P ∈ V := by
        by_contra hnV
        exact (hf _ hR'W hRR' hnV).2 (isUnitIn_localizationAt hfP)
      obtain ⟨h, hhT, hhU⟩ := hcov _ (hB.trans hR hR'spec) hR'V
      exact not_mem_of_isUnit_locAt hP (c := ⟨h, hTR hhT⟩) hhU
        (hP1 (Ideal.subset_span (show ((⟨h, hTR hhT⟩ : R) : K) ∈ T from hhT)))
    obtain ⟨n, hn⟩ := hrad
    exact ⟨n, by rw [spanIn_spanIn]; simpa using (mem_spanIn_iff_mem_idealSpan hTR).2 hn⟩
  · rintro f ⟨hfR, n, hn⟩
    rw [spanIn_spanIn] at hn
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ⟨hRR' hfR, fun hU => ?_⟩⟩
    have hR'spec : R' ∈ Desingularization.LogRegularModels.spec R := (hV.gen hW hRW).2 ⟨hR'W, hRR'⟩
    have hR'A : R' ∈ Desingularization.LogRegularModels.spec A := hB.trans hR hR'spec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hUn : Desingularization.LogRegularModels.IsUnitIn R' (f ^ n) :=
      ⟨pow_mem hU.1 n, pow_ne_zero n hU.2.1, by rw [← inv_pow]; exact pow_mem hU.2.2 n⟩
    have hn' : f ^ n ∈ Desingularization.LogRegularModels.spanIn R' T := spanIn_subset_spanIn_of_le hRR' (subset_spanIn R' T) hn
    by_cases hex : ∃ h ∈ T, Desingularization.LogRegularModels.IsUnitIn R' h
    · obtain ⟨h, hhT, hhU⟩ := hex
      have hsp := (hB.away_chart hA (hTA hhT) hhU.2.1).2
      have hmem : R' ∈ Desingularization.LogRegularModels.spec (away A h) := by rw [hsp]; exact ⟨hR'A, hhU⟩
      exact hR'V ((hT h hhT).2 hmem)
    · push Not at hex
      have hsub : Desingularization.LogRegularModels.spanIn R' T ⊆ Desingularization.LogRegularModels.nonUnits R' := by
        rw [← hB.nonU_add hloc]
        exact spanIn_subset_spanIn_of_le le_rfl fun h hh => subset_spanIn _ _ ⟨hRR' (hTR hh), hex h hh⟩
      exact (hsub hn').2 hUn

theorem exists_finite_spanIn_eq (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) {P : Set K} (hP : P ⊆ A)
    (hne : ∃ f ∈ P, f ≠ 0) : ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.spanIn R P = Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨S₀, hS₀, hfin, hspan⟩ := hB.fin_span (hB.chart hA).1 hP
  obtain ⟨f, hf, hf0⟩ := hne
  have hsub : insert f S₀ ⊆ P := Set.insert_subset hf hS₀
  have hS : Desingularization.LogRegularModels.spanIn A (insert f S₀) = Desingularization.LogRegularModels.spanIn A P := by
    apply Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (hsub.trans (subset_spanIn _ _)))
    rw [← hspan]
    exact spanIn_subset_spanIn_of_le le_rfl ((Set.subset_insert _ _).trans (subset_spanIn _ _))
  refine ⟨insert f S₀, hfin.insert f, hsub.trans hP, ⟨f, Set.mem_insert _ _, hf0⟩, fun R hR => ?_⟩
  rw [← spanIn_spanIn_of_le (le_of_mem_spec hR) P, ← hS, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem exists_mem_not_isU_isU_of_not_le (hB : SubalgebraSpectrumProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hR : R ∈ Desingularization.LogRegularModels.spec A) (hnot : ¬ R ≤ ξ) :
    ∃ a ∈ A, ¬ Desingularization.LogRegularModels.IsUnitIn ξ a ∧ Desingularization.LogRegularModels.IsUnitIn R a := by
  by_contra hc
  push Not at hc
  apply hnot
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 x hx
  have hbξ : Desingularization.LogRegularModels.IsUnitIn ξ b := by
    by_contra hnb
    exact hc b hb hnb hbU
  rw [div_eq_mul_inv]
  exact mul_mem (hAξ ha) hbξ.2.2

theorem setOf_mem_nonU_eq_spanIn_not_isU (hB : SubalgebraSpectrumProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hξA : ξ ∈ Desingularization.LogRegularModels.spec A) (hR : R ∈ Desingularization.LogRegularModels.spec A) :
    {f | f ∈ R ∧ (R ≤ ξ → f ∈ Desingularization.LogRegularModels.nonUnits ξ)} = Desingularization.LogRegularModels.spanIn R {a | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a} := by
  have hlocξ : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA).1
  have hAR := le_of_mem_spec hR
  have hPξ : {a | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a} ⊆ Desingularization.LogRegularModels.nonUnits ξ := fun a ha => ⟨hAξ ha.1, ha.2⟩
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    by_cases hRξ : R ≤ ξ
    · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 f hfR
      have hb0 : b ≠ 0 := hbU.2.1
      have e : b * (a / b) = a := by field_simp
      have haP : ¬ Desingularization.LogRegularModels.IsUnitIn ξ a := by
        have hm : b * (a / b) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
          rw [← hB.nonU_add hlocξ]
          exact Submodule.smul_mem (span ξ (Desingularization.LogRegularModels.nonUnits ξ)) (⟨b, hRξ (hAR hb)⟩ : ξ) (subset_spanIn _ _ (hf hRξ))
        rw [e] at hm
        exact hm.2
      exact mem_spanIn_of_mul_mem hb0 hbU.2.2 (by rw [e]; exact subset_spanIn _ _ ⟨ha, haP⟩)
    · obtain ⟨a, ha, haξ, haU⟩ := exists_mem_not_isU_isU_of_not_le hB hAξ hR hRξ
      have h1 : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R {a | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a} :=
        mem_spanIn_of_mul_mem haU.2.1 haU.2.2 (by rw [mul_one]; exact subset_spanIn _ _ ⟨ha, haξ⟩)
      have hm := Submodule.smul_mem (span R {a | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a}) (⟨f, hfR⟩ : R) h1
      have e : ((⟨f, hfR⟩ : R) • (1 : K) : K) = f := by
        show f * 1 = f
        rw [mul_one]
      rw [e] at hm
      exact hm
  · intro x hx
    refine ⟨spanIn_subset_of_subset (fun a (ha : a ∈ {a : K | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a}) => hAR ha.1) hx, fun hRξ => ?_⟩
    rw [← hB.nonU_add hlocξ]
    exact spanIn_subset_spanIn_of_le hRξ (hPξ.trans (subset_spanIn _ _)) hx

end Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
