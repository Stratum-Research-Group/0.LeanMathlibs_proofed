import Desingularization.SemistableReduction.SeriesFamilies.LaurentEvaluation
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K'} {x : K'} (h : Desingularization.LogRegularModels.IsUnitIn R x) (z : ℤ) : x ^ z ∈ R := by
  rcases z with n | n
  · simpa using R.pow_mem h.1 n
  · rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem h.2.2 _

theorem isUnitIn_of_le {R R' : Subalgebra k K'} (hle : R ≤ R') {x : K'} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R' x :=
  ⟨hle h.1, h.2.1, hle h.2.2⟩

theorem coeff_single_self (n : ℤ) (r : K) : (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff n = r := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_single_of_ne {n m : ℤ} (h : m ≠ n) (r : K) :
    (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm h)]

theorem exists_laurentEval_eq_and_single_coeff_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E)
    {f : K'} (hf : f ∈ E) : ∃ φ : K[T;T⁻¹], laurentEval i μ hμ φ = f ∧
      ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E := by
  have h := hinv f hf
  clear hf
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxE, l, g, rfl⟩ := hx
    refine ⟨AddMonoidAlgebra.single l g, by rw [laurentEval_single], fun n => ?_⟩
    by_cases hn : n = l
    · subst hn; rw [coeff_single_self, laurentEval_single]; exact hxE
    · rw [coeff_single_of_ne hn, AddMonoidAlgebra.single_zero, map_zero]; exact E.zero_mem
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
        have := coeff_single_mul_add 0 n (algebraMap k K a) φ
        rwa [zero_add] at this
      rw [e]
      have e2 : (AddMonoidAlgebra.single n (algebraMap k K a * φ.coeff n) : K[T;T⁻¹]) =
          AddMonoidAlgebra.single 0 (algebraMap k K a) * AddMonoidAlgebra.single n (φ.coeff n) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rw [e2, map_mul, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, ← Algebra.smul_def]
      exact E.smul_mem (h2 n) a

theorem homogeneous_mul_laurentEval_single_coeff_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i F * μ ^ l * laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m)) ∈ E := by
  obtain ⟨ψ, h1, h2⟩ := exists_laurentEval_eq_and_single_coeff_mem i μ hμ hinv hfs
  have e : AddMonoidAlgebra.single l F * φ = ψ := by
    apply laurentEval_injective i μ hμ ht
    rw [map_mul, h1, laurentEval_single, hφ]
  have e2 : ψ.coeff (l + m) = F * φ.coeff m := by rw [← e, coeff_single_mul_add]
  have := h2 (l + m)
  rw [e2, ← AddMonoidAlgebra.single_mul_single, map_mul, laurentEval_single] at this
  exact this

theorem map_mul_pow_pow_mul_zpow_eq (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) (β c : K) (m : ℤ) (M : ℕ) :
    (i β * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) = i (β ^ M * c ^ (-m)) := by
  have h : (μ ^ m) ^ M * (μ ^ M) ^ (-m) = 1 := by
    rw [← zpow_natCast (μ ^ m), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul, ← zpow_add₀ hμ]
    have : m * (M : ℤ) + (M : ℤ) * -m = 0 := by ring
    rw [this, zpow_zero]
  rw [map_mul, map_pow, map_zpow₀, mul_pow, mul_zpow]
  calc i β ^ M * (μ ^ m) ^ M * ((μ ^ M) ^ (-m) * i c ^ (-m))
      = i β ^ M * i c ^ (-m) * ((μ ^ m) ^ M * (μ ^ M) ^ (-m)) := by ring
    _ = _ := by rw [h, mul_one]

end Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
