import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OverconvergentSimpleRoot
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {σ : Type*}

lemma isOverconvergent_inv [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : IsConvergentTaylorMap (k := k) v ψ Λ)
    {g : K} (hg : IsOverconvergent v ψ Λ g) : IsOverconvergent v ψ Λ g⁻¹ := by
  classical
  by_cases h0 : g = 0
  · subst h0; simpa using isOverconvergent_algebraMap (k := k) ψ hG 0
  refine isOverconvergent_of_simple_root ψ hG (Polynomial.C g * Polynomial.X - 1) g⁻¹ (by simp [h0]) (by simp [h0]) ?_
  intro i
  rcases i with _ | _ | i
  · simpa using isOverconvergent_neg (isOverconvergent_algebraMap (k := k) ψ hG 1)
  · simpa [Polynomial.coeff_one] using hg
  · have : (Polynomial.C g * Polynomial.X - 1).coeff (i + 2) = algebraMap k K 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]; simp
    rw [this]; exact isOverconvergent_algebraMap ψ hG 0

def overconvergentField [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : IsConvergentTaylorMap (k := k) v ψ Λ) :
    IntermediateField k K where
  carrier := {g | IsOverconvergent v ψ Λ g}
  mul_mem' := fun ha hb => isOverconvergent_mul hG.pos ha hb
  add_mem' := fun ha hb => isOverconvergent_add ha hb
  one_mem' := by simpa using isOverconvergent_algebraMap (k := k) ψ hG 1
  zero_mem' := by simpa using isOverconvergent_algebraMap (k := k) ψ hG 0
  algebraMap_mem' := fun c => isOverconvergent_algebraMap ψ hG c
  inv_mem' := fun _ hx => isOverconvergent_inv ψ hG hx

theorem isOverconvergent_of_separatingTranscendenceBasis [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : IsConvergentTaylorMap (k := k) v ψ Λ)
    {n : ℕ} (τ : Fin n → K) (hsep : IsSeparatingTranscendenceBasis k τ) (hτ : ∀ i, IsOverconvergent v ψ Λ (τ i)) (g : K) :
    IsOverconvergent v ψ Λ g := by
  set F := IntermediateField.adjoin k (Set.range τ)
  have hFS : F ≤ overconvergentField ψ hG := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hτ)
  have hs : IsSeparable F g := hsep.2 g
  set Q := (minpoly F g).map (algebraMap F K)
  have h1 : Q.eval g = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have h2 : Q.derivative.eval g ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval F g)
  refine isOverconvergent_of_simple_root ψ hG Q g h1 h2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact hFS ((minpoly F g).coeff i).2

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
