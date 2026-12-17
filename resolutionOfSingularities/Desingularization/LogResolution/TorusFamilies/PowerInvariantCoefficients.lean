import Desingularization.LogResolution.TorusFamilies.LaurentEvalCoefficients
namespace Desingularization.LogResolution.Torification.LaurentEvaluation

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial

universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_pow_mul_zpow_mem_of_isPowerInvariant (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hφE : ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E)
    (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧ i F * μ ^ l * i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧
      i (φ.coeff m ^ M * c ^ (-m)) = (i (φ.coeff m) * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) := by
  have hσ := hφE m
  rw [laurentEval_single] at hσ
  have h2 := mul_laurentEval_single_coeff_mem_of_mul_mem i μ hμ ht hinv l F hφ hfs m
  rw [laurentEval_single] at h2
  have eq := (pow_mul_pow_mul_zpow_eq_map i hμ (φ.coeff m) c m M).symm
  refine ⟨?_, ?_, eq⟩
  · rw [eq]
    exact E.mul_mem (E.pow_mem hσ M) (zpow_mem_of_isUnitIn hu _)
  · rw [eq]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ']
    have hre : i F * μ ^ l * (i (φ.coeff m) * μ ^ m * (i (φ.coeff m) * μ ^ m) ^ M' *
        (μ ^ (M' + 1) * i c) ^ (-m))
        = (i F * μ ^ l * (i (φ.coeff m) * μ ^ m)) * (i (φ.coeff m) * μ ^ m) ^ M' *
          (μ ^ (M' + 1) * i c) ^ (-m) := by ring
    rw [hre]
    exact E.mul_mem (E.mul_mem h2 (E.pow_mem hσ M')) (zpow_mem_of_isUnitIn hu _)

theorem exists_coeff_ne_zero_of_laurentEval_ne_zero {i : K →ₐ[k] K'} {μ : K'} {hμ : μ ≠ 0} {φ : K[T;T⁻¹]} (h : laurentEval i μ hμ φ ≠ 0) :
    ∃ m, φ.coeff m ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have hz : φ = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext n
    simp [hc n]
  rw [hz, map_zero]

theorem ne_zero_of_isUnitIn_pow_mul {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} {M : ℕ} {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) : c ≠ 0 := by
  rintro rfl
  apply hu.2.1
  simp

theorem isUnitIn_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R (i x)) :
    Desingularization.LogRegularModels.IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]
  exact h.2.2

theorem exists_mem_comap_eq_div_of_isAffineChart (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hE : Desingularization.LogRegularModels.IsAffineChart E) (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (x : K) :
    ∃ a ∈ E.comap i, ∃ b ∈ E.comap i, b ≠ 0 ∧ x = a / b := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hc := ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hE.2.1 (i x)
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hb
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_of_laurentEval_ne_zero (hφ ▸ hb0)
  have hfs : i x * μ ^ (0 : ℤ) * b ∈ E := by
    rw [zpow_zero, mul_one, hx, div_mul_cancel₀ _ hb0]
    exact ha
  obtain ⟨h1, h2, -⟩ := coeff_pow_mul_zpow_mem_of_isPowerInvariant i μ hμ ht hinv hM hu 0 x hφ hφE hfs m
  have hne : φ.coeff m ^ M * c ^ (-m) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm) (zpow_ne_zero _ hc)
  refine ⟨x * (φ.coeff m ^ M * c ^ (-m)), ?_, φ.coeff m ^ M * c ^ (-m), h1, hne, ?_⟩
  · show i _ ∈ E
    rw [map_mul]
    simpa using h2
  · rw [mul_div_assoc, div_self hne, mul_one]

end Desingularization.LogResolution.Torification.LaurentEvaluation
