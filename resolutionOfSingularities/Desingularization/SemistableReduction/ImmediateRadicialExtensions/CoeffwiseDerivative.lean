import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TwistedDerivations

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  (T : K →ₐ[k] MvPowerSeries (Fin n) K)

noncomputable def taylorPartialDeriv (j : Fin n) : K →ₗ[k] K where
  toFun g := MvPowerSeries.coeff (Finsupp.single j 1) (T g)
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorPartialDeriv_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (x y : K) :
    taylorPartialDeriv T j (x * y) = x * taylorPartialDeriv T j y + taylorPartialDeriv T j x * y := by
  show MvPowerSeries.coeff _ (T (x * y)) = x * MvPowerSeries.coeff _ (T y) +
    MvPowerSeries.coeff _ (T x) * y
  rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd]
  rw [Finset.Nat.antidiagonal_succ]
  simp [hc]

theorem taylorPartialDeriv_basis_eq_ite {τ : Fin n → K} (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (i j : Fin n) : taylorPartialDeriv T j (τ i) = if i = j then 1 else 0 := by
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
  PowerSeries.mk (fun m => taylorPartialDeriv T j (coeff m f))

theorem coeff_coeffwiseDerivative (j : Fin n) (f : PowerSeries K) (m : ℕ) : coeff m (coeffwiseDerivative T j f) = taylorPartialDeriv T j (coeff m f) := by
  simp [coeffwiseDerivative]

theorem coeffwiseDerivative_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (f g : PowerSeries K) :
    coeffwiseDerivative T j (f * g) = f * coeffwiseDerivative T j g + coeffwiseDerivative T j f * g := by
  ext m
  simp only [coeff_coeffwiseDerivative, coeff_mul, map_add, map_sum, taylorPartialDeriv_mul hc, Finset.sum_add_distrib]

theorem coeffwiseDerivative_add (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f + g) = coeffwiseDerivative T j f + coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

theorem coeffwiseDerivative_smul (j : Fin n) (c : k) (f : PowerSeries K) : coeffwiseDerivative T j (c • f) = c • coeffwiseDerivative T j f := by
  ext m; simp [coeff_coeffwiseDerivative]

theorem coeffwiseDerivative_sub (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f - g) = coeffwiseDerivative T j f - coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem coeffwiseDerivative_algHom_eq_sum (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) {τ : Fin n → K}
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (φ : K →ₐ[k] PowerSeries K) (hφ : ∀ g, constantCoeff (φ g) = g) (j : Fin n) (g : K) :
    coeffwiseDerivative T j (φ g) = ∑ i, φ (taylorPartialDeriv T i g) * coeffwiseDerivative T j (φ (τ i)) := by
  let E : K →ₗ[k] PowerSeries K :=
    { toFun := fun g => coeffwiseDerivative T j (φ g) - ∑ i, φ (taylorPartialDeriv T i g) * coeffwiseDerivative T j (φ (τ i))
      map_add' := fun x y => by
        simp only [map_add, coeffwiseDerivative_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c x => by
        simp only [map_smul, coeffwiseDerivative_smul, RingHom.id_apply, smul_sub, Finset.smul_sum, smul_mul_assoc] }
  have hE : ∀ x y, E (x * y) = φ x * E y + E x * φ y := by
    intro x y
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeffwiseDerivative_mul hc, taylorPartialDeriv_mul hc, map_add,
      add_mul, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ i, φ x * φ (taylorPartialDeriv T i y) * coeffwiseDerivative T j (φ (τ i)) =
        φ x * (φ (taylorPartialDeriv T i y) * coeffwiseDerivative T j (φ (τ i))) := fun i => by ring
    have h2 : ∀ i, φ (taylorPartialDeriv T i x) * φ y * coeffwiseDerivative T j (φ (τ i)) =
        φ (taylorPartialDeriv T i x) * coeffwiseDerivative T j (φ (τ i)) * φ y := fun i => by ring
    simp only [h1, h2]; ring
  have h0 : ∀ l, E (τ l) = 0 := by
    intro l
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, taylorPartialDeriv_basis_eq_ite hτ]
    simp [apply_ite φ]
  have hadj := twistedDerivation_eq_zero_of_mem_adjoin φ φ E hE τ h0
  have hz := twistedDerivation_eq_zero_of_isSeparable _ hsep (constantCoeff) φ φ hφ hφ
    (fun r hr => PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hr)) E hE hadj g
  exact sub_eq_zero.1 hz

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
