import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralRoot
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {σ : Type*}

lemma extension_inv [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ)
    {g : K} (hg : Extension v ψ Λ g) : Extension v ψ Λ g⁻¹ := by
  classical
  by_cases h0 : g = 0
  · subst h0
    simpa using isIntegral_algebraMap (k := k) ψ hG 0
  refine isIntegral_root ψ hG (Polynomial.C g * Polynomial.X - 1) g⁻¹ (by simp [h0]) (by simp [h0]) ?_
  intro i
  rcases i with _ | _ | i
  · simpa using isIntegral_neg (isIntegral_algebraMap (k := k) ψ hG 1)
  · simpa [Polynomial.coeff_one] using hg
  · have hc : (Polynomial.C g * Polynomial.X - 1).coeff (i + 2) = algebraMap k K 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      simp
    rw [hc]
    exact isIntegral_algebraMap ψ hG 0

def extensionField [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ) :
    IntermediateField k K where
  carrier := {g | Extension v ψ Λ g}
  mul_mem' := fun ha hb => isIntegral_mul hG.pos ha hb
  add_mem' := fun ha hb => isIntegral_add ha hb
  one_mem' := by simpa using isIntegral_algebraMap (k := k) ψ hG 1
  zero_mem' := by simpa using isIntegral_algebraMap (k := k) ψ hG 0
  algebraMap_mem' := fun c => isIntegral_algebraMap ψ hG c
  inv_mem' := fun _ hx => extension_inv ψ hG hx

theorem extension_of_isSeparatingBasis [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ)
    {n : ℕ} (τ : Fin n → K) (hsep : IsSeparatingBasis k τ) (hτ : ∀ i, Extension v ψ Λ (τ i)) (g : K) :
    Extension v ψ Λ g := by
  set F := IntermediateField.adjoin k (Set.range τ)
  have hFS : F ≤ extensionField ψ hG :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hτ)
  have hs : IsSeparable F g := hsep.2 g
  set Q := (minpoly F g).map (algebraMap F K)
  have h1 : Q.eval g = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have h2 : Q.derivative.eval g ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval F g)
  refine isIntegral_root ψ hG Q g h1 h2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact hFS ((minpoly F g).coeff i).2

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
