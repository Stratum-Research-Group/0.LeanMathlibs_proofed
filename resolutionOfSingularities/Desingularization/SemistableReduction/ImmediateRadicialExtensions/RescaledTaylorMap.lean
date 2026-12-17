import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesAlgHomExt

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n : ℕ}

noncomputable def rescaledTaylorMap (η : K →ₐ[k] P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K) :
    K →ₐ[k] MvPowerSeries (Fin n) P where
  toRingHom := (rescale (fun i => η (τ i))).comp ((MvPowerSeries.map η.toRingHom).comp T.toRingHom)
  commutes' c := by
    classical
    ext I
    have e1 : (algebraMap k (MvPowerSeries (Fin n) K)) c = C (algebraMap k K c) :=
      MvPowerSeries.algebraMap_apply
    have e2 : (algebraMap k (MvPowerSeries (Fin n) P)) c = C (algebraMap k P c) :=
      MvPowerSeries.algebraMap_apply
    show coeff I (rescale (fun i => η (τ i)) (MvPowerSeries.map η.toRingHom (T (algebraMap k K c)))) = _
    rw [T.commutes, e1, e2, coeff_rescale, MvPowerSeries.coeff_map, coeff_C, coeff_C]
    split_ifs with h
    · subst h; simp
    · simp

lemma coeff_rescaledTaylorMap (η : K →ₐ[k] P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K) (g : K)
    (I : Fin n →₀ ℕ) : coeff I (rescaledTaylorMap η T τ g) = (∏ i, η (τ i) ^ I i) * η (coeff I (T g)) := by
  simp only [rescaledTaylorMap, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply, coeff_rescale,
    MvPowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

variable {η : K →ₐ[k] P} {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}
  (hT0 : ∀ g, constantCoeff (T g) = g) (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
include hT0

lemma constantCoeff_rescaledTaylorMap (g : K) : constantCoeff (rescaledTaylorMap η T τ g) = η g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledTaylorMap, coeff_zero_eq_constantCoeff_apply, hT0]
  simp

include hT1 in
lemma rescaledTaylorMap_apply_basisElement (i : Fin n) : rescaledTaylorMap η T τ (τ i) = C (η (τ i)) + η (τ i) • X i := by
  classical
  ext I
  rw [coeff_rescaledTaylorMap, hT1]
  simp only [map_add, coeff_C, coeff_X, coeff_smul, smul_eq_mul]
  by_cases h0 : I = 0
  · subst h0
    have : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h => by
      have := congrArg Finsupp.degree h; simp at this
    simp [this]
  · by_cases h1 : I = Finsupp.single i 1
    · subst h1
      simp only [h0, ↓reduceIte, map_zero, map_one, zero_add, mul_one]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    · simp [h0, h1]

omit hT0 in
lemma norm_coeff_rescaledTaylorMap_le {v : Valuation K ℝ≥0} (hη : ∀ g, ‖η g‖ = v g) {c : ℝ≥0}
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (g : K) (I : Fin n →₀ ℕ) : ‖coeff I (rescaledTaylorMap η T τ g)‖ ≤ ((c : ℝ) ^ 2) ^ I.degree * v g := by
  rw [coeff_rescaledTaylorMap, norm_mul, norm_prod]
  simp only [norm_pow, hη]
  have := hTb g I
  rw [← pow_mul]
  calc (∏ i, (v (τ i) : ℝ) ^ I i) * (v (coeff I (T g)) : ℝ)
      = ((v (coeff I (T g)) * ∏ i, v (τ i) ^ I i : ℝ≥0) : ℝ) := by push_cast; ring
    _ ≤ ((c ^ (2 * I.degree) * v g : ℝ≥0) : ℝ) := by exact_mod_cast this
    _ = (c : ℝ) ^ (2 * I.degree) * v g := by push_cast; ring

include hT1 in
lemma representsCoordinates_rescaledTaylorMap [IsUltrametricDist P] {v : Valuation K ℝ≥0} (hη : ∀ g, ‖η g‖ = v g)
    (hτ0 : ∀ i, τ i ≠ 0) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasUnitCostCoordinatePresentation v (rescaledTaylorMap η T τ) := by
  intro i
  have hne : η (τ i) ≠ 0 := by
    intro h; have := hη (τ i); rw [h, norm_zero] at this
    exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
  refine ⟨τ i, (η (τ i))⁻¹, -1, ?_, ?_, by simp⟩
  · rw [rescaledTaylorMap_apply_basisElement hT0 hT1, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_eq_C_mul,
      ← map_mul, inv_mul_cancel₀ hne, map_one]
    simp
  · rw [norm_inv, hη, inv_mul_cancel₀]
    intro h; exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast h))

end Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
