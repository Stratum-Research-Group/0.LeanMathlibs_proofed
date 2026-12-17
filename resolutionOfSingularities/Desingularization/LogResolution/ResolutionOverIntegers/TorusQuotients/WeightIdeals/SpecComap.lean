import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial

universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_div_mem_comap (i : K →ₐ[k] K') (μ : K') (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E) (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) (x : K) :
    ∃ a ∈ E.comap i, ∃ b ∈ E.comap i, b ≠ 0 ∧ x = a / b := by
  have hμ : μ ≠ 0 := ne_zero_of_isTranscendentalOverImage ht
  have hc := ne_zero_of_isUnitIn_pow_mul_map hu
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hE.2.1 (i x)
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hb
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_of_laurentEval_ne_zero (hφ ▸ hb0)
  have hfs : i x * μ ^ (0 : ℤ) * b ∈ E := by
    rw [zpow_zero, mul_one, hx, div_mul_cancel₀ _ hb0]
    exact ha
  obtain ⟨h1, h2, -⟩ := map_coeff_pow_mul_zpow_mem i μ hμ ht hinv hM hu 0 x hφ hφE hfs m
  have hne : φ.coeff m ^ M * c ^ (-m) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm) (zpow_ne_zero _ hc)
  refine ⟨x * (φ.coeff m ^ M * c ^ (-m)), ?_, φ.coeff m ^ M * c ^ (-m), h1, hne, ?_⟩
  · show i _ ∈ E
    rw [map_mul]
    simpa using h2
  · rw [mul_div_assoc, div_self hne, mul_one]

variable [FaithfulSMul k K']

theorem exists_isUnitIn_mul_mem_of_mem_spec (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (i : K →ₐ[k] K') (μ : K') (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ spec E) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ R') :
    ∃ D : K, i D ∈ E ∧ i F * μ ^ l * i D ∈ E ∧ IsUnitIn R' (i D) := by
  have hμ : μ ≠ 0 := ne_zero_of_isTranscendentalOverImage ht
  obtain ⟨hloc, hle, hfr⟩ := hb.spec_iff.1 hR
  obtain ⟨a, ha, s, hs, hsU, hfe⟩ := hfr _ hf
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hs
  have hfs : i F * μ ^ l * s ∈ E := by
    rw [hfe, div_mul_cancel₀ _ hsU.2.1]
    exact ha
  have hex : ∃ m, IsUnitIn R' (laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m))) := by
    by_contra hc
    push Not at hc
    have hmem : s ∈ nonUnitsIn R' := by
      rw [← hb.nonU_add hloc, ← hφ, laurentEval_eq_sum_single]
      exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨hle (hφE n), hc n⟩
    exact hmem.2 hsU
  obtain ⟨m, hm⟩ := hex
  obtain ⟨h1, h2, heq⟩ := map_coeff_pow_mul_zpow_mem i μ hμ ht hinv hM hu l F hφ hφE hfs m
  refine ⟨_, h1, h2, ⟨hle h1, ?_, ?_⟩⟩
  · rw [heq]
    rw [laurentEval_single] at hm
    exact mul_ne_zero (pow_ne_zero _ hm.2.1) (zpow_ne_zero _ hu.2.1)
  · rw [heq, mul_inv, ← inv_pow, zpow_neg, inv_inv]
    rw [laurentEval_single] at hm
    exact R'.mul_mem (R'.pow_mem hm.2.2 _) (zpow_mem_of_isUnitIn (isUnitIn_mono hle hu) _)

theorem comap_mem_spec_comap [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (i : K →ₐ[k] K') (μ : K') (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ spec E) :
    R'.comap i ∈ spec (E.comap i) := by
  obtain ⟨hloc, hle, -⟩ := hb.spec_iff.1 hR
  refine hb.spec_iff.2 ⟨fun x hx => ?_, fun x hx => hle hx, fun x hx => ?_⟩
  · rcases hloc (i x) hx with h | h
    · exact Or.inl (isUnitIn_comap i h)
    · right
      apply isUnitIn_comap i
      simpa using h
  · have hx' : i x * μ ^ (0 : ℤ) ∈ R' := by simpa using hx
    obtain ⟨D, h1, h2, h3⟩ := exists_isUnitIn_mul_mem_of_mem_spec hb i μ ht hinv hM hu hR 0 x hx'
    have hD : D ≠ 0 := fun h => h3.2.1 (by simp [h])
    refine ⟨x * D, ?_, D, h1, isUnitIn_comap i h3, ?_⟩
    · show i (x * D) ∈ E
      rw [map_mul]
      simpa using h2
    · rw [mul_div_assoc, div_self hD, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
