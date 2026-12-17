import Desingularization.SemistableReduction.SeriesFamilies.LaurentEvaluationComap
namespace Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_unit_denominator_of_mem_spec (hb : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ R') :
    ∃ D : K, i D ∈ E ∧ i F * μ ^ l * i D ∈ E ∧ Desingularization.LogRegularModels.IsUnitIn R' (i D) := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨hloc, hle, hfr⟩ := hb.spec_iff.1 hR
  obtain ⟨a, ha, s, hs, hsU, hfe⟩ := hfr _ hf
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_coeff_mem i μ hμ hinv hs
  have hfs : i F * μ ^ l * s ∈ E := by
    rw [hfe, div_mul_cancel₀ _ hsU.2.1]
    exact ha
  have hex : ∃ m, Desingularization.LogRegularModels.IsUnitIn R' (laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m))) := by
    by_contra hc
    push Not at hc
    have hmem : s ∈ Desingularization.LogRegularModels.nonUnits R' := by
      rw [← hb.nonU_add hloc, ← hφ, laurentEval_eq_sum_single]
      exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨hle (hφE n), hc n⟩
    exact hmem.2 hsU
  obtain ⟨m, hm⟩ := hex
  obtain ⟨h1, h2, heq⟩ := map_coeff_pow_mul_zpow_mem i μ hμ ht hinv hM hu l F hφ hφE hfs m
  rw [laurentEval_single] at hm
  refine ⟨_, h1, h2, ⟨hle h1, ?_, ?_⟩⟩
  · rw [heq]
    exact mul_ne_zero (pow_ne_zero _ hm.2.1) (zpow_ne_zero _ hu.2.1)
  · rw [heq, mul_inv, ← inv_pow, zpow_neg, inv_inv]
    exact R'.mul_mem (R'.pow_mem hm.2.2 _) (zpow_mem_of_isUnitIn (isUnitIn_of_le hle hu) _)

theorem comap_mem_spec_comap (hb : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) :
    R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i) := by
  obtain ⟨hloc, hle, -⟩ := hb.spec_iff.1 hR
  refine hb.spec_iff.2 ⟨fun x hx => ?_, fun x hx => hle hx, fun x hx => ?_⟩
  · rcases hloc (i x) hx with h | h
    · exact Or.inl (isUnitIn_comap i h)
    · right
      apply isUnitIn_comap i
      simpa using h
  · have hx' : i x * μ ^ (0 : ℤ) ∈ R' := by simpa using hx
    obtain ⟨D, h1, h2, h3⟩ := exists_unit_denominator_of_mem_spec hb i μ ht hinv hM hu hR 0 x hx'
    have hD : D ≠ 0 := fun h => h3.2.1 (by simp [h])
    refine ⟨x * D, ?_, D, h1, isUnitIn_comap i h3, ?_⟩
    · show i (x * D) ∈ E
      rw [map_mul]
      simpa using h2
    · rw [mul_div_assoc, div_self hD, mul_one]

end Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
