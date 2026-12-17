import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Twists
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  (T : K →ₐ[k] MvPowerSeries (Fin n) K)

noncomputable def totalDegree (j : Fin n) : K →ₗ[k] K where
  toFun g := MvPowerSeries.coeff (Finsupp.single j 1) (T g)
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem derivativeT_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (x y : K) :
    totalDegree T j (x * y) = x * totalDegree T j y + totalDegree T j x * y := by
  show MvPowerSeries.coeff _ (T (x * y)) = x * MvPowerSeries.coeff _ (T y) +
    MvPowerSeries.coeff _ (T x) * y
  rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd]
  rw [Finset.Nat.antidiagonal_succ]
  simp [hc]

theorem derivativeT_tau {τ : Fin n → K} (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (i j : Fin n) : totalDegree T j (τ i) = if i = j then 1 else 0 := by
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
noncomputable def polynomialDegree (j : Fin n) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun m => totalDegree T j (coeff m f))

theorem coeff_derivativeP (j : Fin n) (f : PowerSeries K) (m : ℕ) : coeff m (polynomialDegree T j f) = totalDegree T j (coeff m f) := by
  simp [polynomialDegree]

theorem derivativeP_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (f g : PowerSeries K) :
    polynomialDegree T j (f * g) = f * polynomialDegree T j g + polynomialDegree T j f * g := by
  ext m
  simp only [coeff_derivativeP, coeff_mul, map_add, map_sum, derivativeT_mul hc, Finset.sum_add_distrib]

theorem derivativeP_add (j : Fin n) (f g : PowerSeries K) : polynomialDegree T j (f + g) = polynomialDegree T j f + polynomialDegree T j g := by
  ext m; simp [coeff_derivativeP]

theorem derivativeP_smul (j : Fin n) (c : k) (f : PowerSeries K) : polynomialDegree T j (c • f) = c • polynomialDegree T j f := by
  ext m; simp [coeff_derivativeP]

theorem derivativeP_sub (j : Fin n) (f g : PowerSeries K) : polynomialDegree T j (f - g) = polynomialDegree T j f - polynomialDegree T j g := by
  ext m; simp [coeff_derivativeP]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem chain_rule (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) {τ : Fin n → K}
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (φ : K →ₐ[k] PowerSeries K) (hφ : ∀ g, constantCoeff (φ g) = g) (j : Fin n) (g : K) :
    polynomialDegree T j (φ g) = ∑ i, φ (totalDegree T i g) * polynomialDegree T j (φ (τ i)) := by
  let E : K →ₗ[k] PowerSeries K :=
    { toFun := fun g => polynomialDegree T j (φ g) - ∑ i, φ (totalDegree T i g) * polynomialDegree T j (φ (τ i))
      map_add' := fun x y => by
        simp only [map_add, derivativeP_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c x => by
        simp only [map_smul, derivativeP_smul, RingHom.id_apply, smul_sub, Finset.smul_sum, smul_mul_assoc] }
  have hE : ∀ x y, E (x * y) = φ x * E y + E x * φ y := by
    intro x y
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, map_mul, derivativeP_mul hc, derivativeT_mul hc, map_add,
      add_mul, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ i, φ x * φ (totalDegree T i y) * polynomialDegree T j (φ (τ i)) =
        φ x * (φ (totalDegree T i y) * polynomialDegree T j (φ (τ i))) := fun i => by ring
    have h2 : ∀ i, φ (totalDegree T i x) * φ y * polynomialDegree T j (φ (τ i)) =
        φ (totalDegree T i x) * polynomialDegree T j (φ (τ i)) * φ y := fun i => by ring
    simp only [h1, h2]; ring
  have h0 : ∀ l, E (τ l) = 0 := by
    intro l
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, derivativeT_tau hτ]
    simp [apply_ite φ]
  have hadj := adjoin_twist φ φ E hE τ h0
  have hz := twist_zero _ hsep (constantCoeff) φ φ hφ hφ
    (fun r hr => PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hr)) E hE hadj g
  exact sub_eq_zero.1 hz

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
