import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HomogeneousLocalizationAway
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem setOf_mem_nonUnitsIn_compl_eq_radicalIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {A : Subalgebra k K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) {T : Set K} (hT : ∀ h ∈ T, h ∈ A ∧ spec (localizationAway A h) ⊆ V)
    (hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ T, IsUnitIn R' h) {R : Subalgebra k K} (hR : R ∈ spec A) :
    {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'} = radicalIn R (spanIn R T) := by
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
    exact ⟨n, by rw [spanIn_spanIn]; simpa using (mem_spanIn_iff hTR).2 hn⟩
  · rintro f ⟨hfR, n, hn⟩
    rw [spanIn_spanIn] at hn
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ⟨hRR' hfR, fun hU => ?_⟩⟩
    have hR'spec : R' ∈ spec R := (hV.gen hW hRW).2 ⟨hR'W, hRR'⟩
    have hR'A : R' ∈ spec A := hB.trans hR hR'spec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hUn : IsUnitIn R' (f ^ n) :=
      ⟨pow_mem hU.1 n, pow_ne_zero n hU.2.1, by rw [← inv_pow]; exact pow_mem hU.2.2 n⟩
    have hn' : f ^ n ∈ spanIn R' T := spanIn_subset_spanIn_of_le hRR' (subset_spanIn R' T) hn
    by_cases hex : ∃ h ∈ T, IsUnitIn R' h
    · obtain ⟨h, hhT, hhU⟩ := hex
      have hsp := (hB.away_chart hA (hTA hhT) hhU.2.1).2
      have : R' ∈ spec (localizationAway A h) := by rw [hsp]; exact ⟨hR'A, hhU⟩
      exact hR'V ((hT h hhT).2 this)
    · push Not at hex
      have hsub : spanIn R' T ⊆ nonUnitsIn R' := by
        rw [← hB.nonU_add hloc]
        exact spanIn_subset_spanIn_of_le le_rfl fun h hh => subset_spanIn _ _ ⟨hRR' (hTR hh), hex h hh⟩
      exact (hsub hn').2 hUn

theorem exists_finite_spanIn_eq (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {P : Set K} (hP : P ⊆ A)
    (hne : ∃ f ∈ P, f ≠ 0) : ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ spec A, spanIn R P = spanIn R S := by
  obtain ⟨S₀, hS₀, hfin, hspan⟩ := hB.fin_span (hB.chart hA).1 hP
  obtain ⟨f, hf, hf0⟩ := hne
  have hsub : insert f S₀ ⊆ P := Set.insert_subset hf hS₀
  have hS : spanIn A (insert f S₀) = spanIn A P := by
    apply Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (hsub.trans (subset_spanIn _ _)))
    rw [← hspan]; exact spanIn_subset_spanIn_of_le le_rfl ((Set.subset_insert _ _).trans (subset_spanIn _ _))
  refine ⟨insert f S₀, hfin.insert f, hsub.trans hP, ⟨f, Set.mem_insert _ _, hf0⟩, fun R hR => ?_⟩
  rw [← spanIn_spanIn_of_le (le_of_mem_spec hR) P, ← hS, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem exists_isUnitIn_not_isUnitIn_of_not_le (hB : SubalgebraSpecProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hR : R ∈ spec A) (hnot : ¬ R ≤ ξ) :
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

theorem setOf_mem_nonUnitsIn_eq_spanIn (hB : SubalgebraSpecProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) (hR : R ∈ spec A) :
    {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)} = spanIn R {a | a ∈ A ∧ ¬ IsUnitIn ξ a} := by
  have hlocξ : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA).1
  have hAR := le_of_mem_spec hR
  have hPξ : {a | a ∈ A ∧ ¬ IsUnitIn ξ a} ⊆ nonUnitsIn ξ := fun a ha => ⟨hAξ ha.1, ha.2⟩
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    by_cases hRξ : R ≤ ξ
    · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 f hfR
      have hb0 : b ≠ 0 := hbU.2.1
      have e : b * (a / b) = a := by field_simp
      have haP : ¬ IsUnitIn ξ a := by
        have : b * (a / b) ∈ nonUnitsIn ξ := by
          rw [← hB.nonU_add hlocξ]
          exact Submodule.smul_mem (span ξ (nonUnitsIn ξ)) (⟨b, hRξ (hAR hb)⟩ : ξ) (subset_spanIn _ _ (hf hRξ))
        rw [e] at this; exact this.2
      exact mem_spanIn_of_mul_mem hb0 hbU.2.2 (by rw [e]; exact subset_spanIn _ _ ⟨ha, haP⟩)
    · obtain ⟨a, ha, haξ, haU⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hB hAξ hR hRξ
      have h1 : (1 : K) ∈ spanIn R {a | a ∈ A ∧ ¬ IsUnitIn ξ a} :=
        mem_spanIn_of_mul_mem haU.2.1 haU.2.2 (by rw [mul_one]; exact subset_spanIn _ _ ⟨ha, haξ⟩)
      have := Submodule.smul_mem (span R {a | a ∈ A ∧ ¬ IsUnitIn ξ a}) (⟨f, hfR⟩ : R) h1
      have e : ((⟨f, hfR⟩ : R) • (1 : K) : K) = f := by show f * 1 = f; rw [mul_one]
      rw [e] at this; exact this
  · intro x hx
    have hPR : {a | a ∈ A ∧ ¬ IsUnitIn ξ a} ⊆ R := fun a ha => hAR ha.1
    refine ⟨spanIn_subset hPR hx, fun hRξ => ?_⟩
    rw [← hB.nonU_add hlocξ]
    exact spanIn_subset_spanIn_of_le hRξ (hPξ.trans (subset_spanIn _ _)) hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
