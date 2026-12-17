import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousDecomposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_pow_mul_zpow_mem_and_mul_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra vk.integer K'} (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : evalLaurent i μ hμ φ = s) (hφE : ∀ n, evalLaurent i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E)
    (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧ i F * μ ^ l * i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧
      i (φ.coeff m ^ M * c ^ (-m)) = (i (φ.coeff m) * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) := by
  have hσ := hφE m
  rw [evalLaurent_single] at hσ
  have h2 := mul_evalLaurent_single_mem_of_mul_mem i μ hμ ht hinv l F hφ hfs m
  rw [evalLaurent_single] at h2
  have eq := (pow_mul_zpow_neg_eq_algHom i hμ (φ.coeff m) c m M).symm
  refine ⟨?_, ?_, eq⟩
  · rw [eq]; exact E.mul_mem (E.pow_mem hσ M) (zpow_mem_of_isUnitIn hu _)
  · rw [eq]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ']
    have : i F * μ ^ l * (i (φ.coeff m) * μ ^ m * (i (φ.coeff m) * μ ^ m) ^ M' * (μ ^ (M' + 1) * i c) ^ (-m))
        = (i F * μ ^ l * (i (φ.coeff m) * μ ^ m)) * (i (φ.coeff m) * μ ^ m) ^ M' *
          (μ ^ (M' + 1) * i c) ^ (-m) := by ring
    rw [this]
    exact E.mul_mem (E.mul_mem h2 (E.pow_mem hσ M')) (zpow_mem_of_isUnitIn hu _)

theorem exists_coeff_ne_zero_of_evalLaurent_ne_zero {i : K →ₐ[k] K'} {μ : K'} {hμ : μ ≠ 0} {φ : K[T;T⁻¹]} (h : evalLaurent i μ hμ φ ≠ 0) :
    ∃ m, φ.coeff m ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : φ = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext n; simp [hc n]
  rw [this, map_zero]

theorem ne_zero_of_isUnitIn_pow_mul {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'} {M : ℕ} {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) : c ≠ 0 := by
  rintro rfl; apply hu.2.1; simp

theorem isUnitIn_comap (i : K →ₐ[k] K') {R : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn R (i x)) :
    IsUnitIn (R.comap (i.restrictScalars vk.integer)) x := by
  refine ⟨h.1, fun hx => h.2.1 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]; exact h.2.2

theorem exists_mem_comap_eq_div (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra vk.integer K'} (hE : GlobalPrincipalization.IsAffineChart E) (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) (x : K) :
    ∃ a ∈ E.comap (i.restrictScalars vk.integer), ∃ b ∈ E.comap (i.restrictScalars vk.integer), b ≠ 0 ∧ x = a / b := by
  have hμ : μ ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hc := ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hE.2.1 (i x)
  obtain ⟨φ, hφ, hφE⟩ := exists_homogeneous_decomposition_mem i μ hμ hinv hb
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_of_evalLaurent_ne_zero (hφ ▸ hb0)
  have hfs : i x * μ ^ (0 : ℤ) * b ∈ E := by
    rw [zpow_zero, mul_one, hx, div_mul_cancel₀ _ hb0]; exact ha
  obtain ⟨h1, h2, -⟩ := coeff_pow_mul_zpow_mem_and_mul_mem i μ hμ ht hinv hM hu 0 x hφ hφE hfs m
  refine ⟨x * (φ.coeff m ^ M * c ^ (-m)), ?_, φ.coeff m ^ M * c ^ (-m), h1, ?_, ?_⟩
  · show i _ ∈ E
    rw [map_mul]; simpa using h2
  · exact mul_ne_zero (pow_ne_zero _ hm) (zpow_ne_zero _ hc)
  · rw [mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ hm) (zpow_ne_zero _ hc)), mul_one]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
