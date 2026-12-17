import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DegreeZeroOrthogonalBasis
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeries
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {j : ℕ}

lemma scaledMonomial_C_mul (c : H) (Ξ : Fin j → series j H) (K : Fin j →₀ ℕ) :
    monomialSet (fun m => C c * Ξ m) K = C (c ^ K.degree) * monomialSet Ξ K := by
  simp only [monomialSet, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree]
  rfl

variable (H₀ : Subfield H) (T₀ : H₀ →+* MvPowerSeries (Fin j) H₀) (lam : H)
  (Ξ : Fin j → series j H)

lemma hasSubst_smul_X (hΞ : ∀ m, constantCoeff (Ξ m) = 0) : HasSubst (fun m => C lam⁻¹ * Ξ m) :=
  hasSubst_of_constantCoeff_zero fun m => by simp [hΞ m]

noncomputable def initialMap (hΞ : ∀ m, constantCoeff (Ξ m) = 0) : H₀ →+* series j H :=
  ((substAlgHom (hasSubst_smul_X lam Ξ hΞ)).toRingHom).comp ((MvPowerSeries.map H₀.subtype).comp T₀)

lemma baseMap_apply (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) :
    initialMap H₀ T₀ lam Ξ hΞ y = subst (fun m => C lam⁻¹ * Ξ m) (MvPowerSeries.map H₀.subtype (T₀ y)) := by
  rw [initialMap, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]

lemma coeff_baseMap (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) (J : Fin j →₀ ℕ) :
    coeff J (initialMap H₀ T₀ lam Ξ hΞ y) = ∑ K ∈ (finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      ((coeff K (T₀ y) : H₀) : H) * coeff J (monomialSet (fun m => C lam⁻¹ * Ξ m) K) := by
  have h0 : ∀ m, constantCoeff ((fun m => C lam⁻¹ * Ξ m) m) = 0 := fun m => by simp [hΞ m]
  rw [baseMap_apply, ← comp_eq_subst h0, coeff_comp]
  refine tsum_eq_sum fun K hK => ?_
  rw [Set.Finite.mem_toFinset] at hK
  rw [support_monomial h0 K J (lt_of_not_ge hK), mul_zero]

lemma constantCoeff_baseMap (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) : constantCoeff (initialMap H₀ T₀ lam Ξ hΞ y) = ((constantCoeff (T₀ y) : H₀) : H) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_baseMap]
  rw [Finset.sum_eq_single 0]
  · simp [monomialSet]
  · intro K hK hK0
    rw [Set.Finite.mem_toFinset] at hK
    have hK' : K.degree ≤ (0 : Fin j →₀ ℕ).degree := hK
    rw [map_zero, nonpos_iff_eq_zero, Finsupp.degree_eq_zero_iff] at hK'
    exact absurd hK' hK0
  · intro h; exact absurd (by simp : (0 : Fin j →₀ ℕ) ∈ _) h

lemma norm_baseMap_le (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (hT : ∀ y I, ‖coeff I (T₀ y)‖ ≤ ‖y‖) (hΞi : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Ξ m)) {l ν : ℝ}
    (hlam : ‖lam‖ = l) (hl : 0 < l) (hν : 0 < ν) (hνl : ν ≤ l) (hν1 : ν ≤ 1) (y : H₀)
    (J : Fin j →₀ ℕ) : ‖coeff J (initialMap H₀ T₀ lam Ξ hΞ y)‖ * ν ^ J.degree ≤ ‖y‖ := by
  rw [coeff_baseMap]
  have hνJ : 0 < ν ^ J.degree := pow_pos hν _
  rw [← le_div_iff₀ hνJ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K hK => ?_
  rw [Set.Finite.mem_toFinset] at hK
  have hKJ : K.degree ≤ J.degree := hK
  rw [scaledMonomial_C_mul, coeff_C_mul, norm_mul, norm_mul, norm_pow, norm_inv, hlam]
  have h1 : ‖((coeff K (T₀ y) : H₀) : H)‖ ≤ ‖y‖ := hT y K
  have h2 : ‖coeff J (monomialSet Ξ K)‖ ≤ 1 := isIntegral_monomials hΞi K J
  have h3 : ν ^ J.degree ≤ l ^ K.degree :=
    (pow_le_pow_of_le_one hν.le hν1 hKJ).trans (pow_le_pow_left₀ hν.le hνl _)
  rw [le_div_iff₀ hνJ]
  calc ‖((coeff K (T₀ y) : H₀) : H)‖ * ((l⁻¹) ^ K.degree * ‖coeff J (monomialSet Ξ K)‖) * ν ^ J.degree
      ≤ ‖y‖ * ((l⁻¹) ^ K.degree * 1) * l ^ K.degree := by gcongr
    _ = ‖y‖ := by rw [mul_one, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos hl _).ne', mul_one]
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness
