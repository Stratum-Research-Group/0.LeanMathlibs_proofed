import Desingularization.LogResolution.UniformizationStates.TwistedDerivation
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  (T : K →ₐ[k] MvPowerSeries (Fin n) K)

noncomputable def taylorDerivative (j : Fin n) : K →ₗ[k] K where
  toFun g := MvPowerSeries.coeff (Finsupp.single j 1) (T g)
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorDerivative_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (x y : K) :
    taylorDerivative T j (x * y) = x * taylorDerivative T j y + taylorDerivative T j x * y := by
  show MvPowerSeries.coeff _ (T (x * y)) = x * MvPowerSeries.coeff _ (T y) +
    MvPowerSeries.coeff _ (T x) * y
  rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd]
  rw [Finset.Nat.antidiagonal_succ]
  simp [hc]

theorem taylorDerivative_coordinate {τ : Fin n → K} (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (i j : Fin n) : taylorDerivative T j (τ i) = if i = j then 1 else 0 := by
  show MvPowerSeries.coeff _ (T (τ i)) = _
  rw [hτ, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have h1 : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ 0 := by simp
  simp only [h1, if_false, zero_add]
  by_cases hij : i = j
  · simp [hij]
  · have : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; exact hij ((Finsupp.single_left_injective one_ne_zero) h).symm
    simp [hij, this]

variable (T) in
noncomputable def coeffwiseDerivative (j : Fin n) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun m => taylorDerivative T j (coeff m f))

theorem coeff_coeffwiseDerivative (j : Fin n) (f : PowerSeries K) (m : ℕ) : coeff m (coeffwiseDerivative T j f) = taylorDerivative T j (coeff m f) := by
  simp [coeffwiseDerivative]

theorem coeffwiseDerivative_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (f g : PowerSeries K) :
    coeffwiseDerivative T j (f * g) = f * coeffwiseDerivative T j g + coeffwiseDerivative T j f * g := by
  ext m
  simp only [coeff_coeffwiseDerivative, coeff_mul, map_add, map_sum, taylorDerivative_mul hc, Finset.sum_add_distrib]

theorem coeffwiseDerivative_add (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f + g) = coeffwiseDerivative T j f + coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

theorem coeffwiseDerivative_sub (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f - g) = coeffwiseDerivative T j f - coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
