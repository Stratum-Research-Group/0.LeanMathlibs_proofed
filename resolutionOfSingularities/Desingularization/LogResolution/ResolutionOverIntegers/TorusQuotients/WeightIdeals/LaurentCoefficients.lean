import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_laurentEval_eq_and_single_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E)
    {f : K'} (hf : f ∈ E) : ∃ φ : K[T;T⁻¹], laurentEval i μ hμ φ = f ∧
      ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E := by
  have h := hinv f hf
  clear hf
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxE, l, g, rfl⟩ := hx
    refine ⟨AddMonoidAlgebra.single l g, by rw [laurentEval_single], fun n => ?_⟩
    by_cases hn : n = l
    · subst hn
      rw [coeff_single_self, laurentEval_single]
      exact hxE
    · rw [coeff_single_of_ne hn, AddMonoidAlgebra.single_zero, map_zero]
      exact E.zero_mem
  | zero => exact ⟨0, map_zero _, fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, h1, h2⟩ := hx
    obtain ⟨ψ, h3, h4⟩ := hy
    refine ⟨φ + ψ, by rw [map_add, h1, h3], fun n => ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add, map_add]
    exact E.add_mem (h2 n) (h4 n)
  | smul a x _ hx =>
    obtain ⟨φ, h1, h2⟩ := hx
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap k K a) * φ, ?_, fun n => ?_⟩
    · rw [map_mul, h1, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, Algebra.smul_def]
    · have e : (AddMonoidAlgebra.single 0 (algebraMap k K a) * φ).coeff n =
          algebraMap k K a * φ.coeff n := by
        have := coeff_single_mul 0 n (algebraMap k K a) φ
        rwa [zero_add] at this
      rw [e]
      have e2 : (AddMonoidAlgebra.single n (algebraMap k K a * φ.coeff n) : K[T;T⁻¹]) =
          AddMonoidAlgebra.single 0 (algebraMap k K a) * AddMonoidAlgebra.single n (φ.coeff n) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rw [e2, map_mul, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, ← Algebra.smul_def]
      exact E.smul_mem (h2 n) a

theorem mul_laurentEval_single_coeff_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i F * μ ^ l * laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m)) ∈ E := by
  obtain ⟨ψ, h1, h2⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hfs
  have e : AddMonoidAlgebra.single l F * φ = ψ := by
    apply laurentEval_injective i μ hμ ht
    rw [map_mul, h1, laurentEval_single, hφ]
  have e2 : ψ.coeff (l + m) = F * φ.coeff m := by rw [← e, coeff_single_mul]
  have := h2 (l + m)
  rw [e2, ← AddMonoidAlgebra.single_mul_single, map_mul, laurentEval_single] at this
  exact this

theorem pow_mul_zpow_eq_map (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) (β c : K) (m : ℤ) (M : ℕ) :
    (i β * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) = i (β ^ M * c ^ (-m)) := by
  have h : (μ ^ m) ^ M * (μ ^ M) ^ (-m) = 1 := by
    rw [← zpow_natCast (μ ^ m), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul, ← zpow_add₀ hμ]
    have : m * (M : ℤ) + (M : ℤ) * -m = 0 := by ring
    rw [this, zpow_zero]
  rw [map_mul, map_pow, map_zpow₀, mul_pow, mul_zpow]
  calc i β ^ M * (μ ^ m) ^ M * ((μ ^ M) ^ (-m) * i c ^ (-m))
      = i β ^ M * i c ^ (-m) * ((μ ^ m) ^ M * (μ ^ M) ^ (-m)) := by ring
    _ = _ := by rw [h, mul_one]

theorem map_coeff_pow_mul_zpow_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hφE : ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E)
    (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧ i F * μ ^ l * i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧
      i (φ.coeff m ^ M * c ^ (-m)) = (i (φ.coeff m) * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) := by
  have hσ := hφE m
  rw [laurentEval_single] at hσ
  have h2 := mul_laurentEval_single_coeff_mem i μ hμ ht hinv l F hφ hfs m
  rw [laurentEval_single] at h2
  have eq := (pow_mul_zpow_eq_map i hμ (φ.coeff m) c m M).symm
  refine ⟨?_, ?_, eq⟩
  · rw [eq]
    exact E.mul_mem (E.pow_mem hσ M) (zpow_mem_of_isUnitIn hu _)
  · rw [eq]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ']
    have : i F * μ ^ l * (i (φ.coeff m) * μ ^ m * (i (φ.coeff m) * μ ^ m) ^ M' * (μ ^ (M' + 1) * i c) ^ (-m))
        = (i F * μ ^ l * (i (φ.coeff m) * μ ^ m)) * (i (φ.coeff m) * μ ^ m) ^ M' *
          (μ ^ (M' + 1) * i c) ^ (-m) := by ring
    rw [this]
    exact E.mul_mem (E.mul_mem h2 (E.pow_mem hσ M')) (zpow_mem_of_isUnitIn hu _)

theorem exists_coeff_ne_zero_of_laurentEval_ne_zero {i : K →ₐ[k] K'} {μ : K'} {hμ : μ ≠ 0} {φ : K[T;T⁻¹]} (h : laurentEval i μ hμ φ ≠ 0) :
    ∃ m, φ.coeff m ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : φ = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext n
    simp [hc n]
  rw [this, map_zero]

theorem ne_zero_of_isUnitIn_pow_mul_map {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} {M : ℕ} {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) : c ≠ 0 := by
  rintro rfl
  apply hu.2.1
  simp

theorem isUnitIn_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : IsUnitIn R (i x)) :
    IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]
  exact h.2.2

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
