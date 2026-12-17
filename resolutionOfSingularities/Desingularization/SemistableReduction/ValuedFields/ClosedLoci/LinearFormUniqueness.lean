import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LinearFormSupport
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {N : ℕ} {ε ε' : Fin j → series j K}

lemma isLinearMap_linearForm (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, support (N + 1) (ε m - ε' m)) (H : series j K) (J : Fin j →₀ ℕ) (hJ : J.degree = N + 1) :
    coeff J (comparison ε H) - coeff J (comparison ε' H) =
      ∑ b, coeff (Finsupp.single b 1) H * coeff J (ε b - ε' b) := by
  rw [coeff_comp_finite h0, coeff_comp_finite h0', ← Finset.sum_sub_distrib]
  set T := (finite_setOf_degree_le (σ := Fin j) J.degree).toFinset
  have hterm : ∀ I ∈ T, coeff I H * coeff J (monomialSet ε I) - coeff I H * coeff J (monomialSet ε' I) =
      ∑ b, if Finsupp.single b 1 = I then coeff I H * coeff J (ε b - ε' b) else 0 := by
    intro I _
    by_cases h1 : I.degree = 1
    · obtain ⟨b0, rfl⟩ := degree_linearForm_eq_one h1
      rw [Finset.sum_eq_single b0]
      · rw [if_pos rfl, linearForm_monomial_single, linearForm_monomial_single, pow_one, pow_one, map_sub, mul_sub]
      · intro b _ hb
        rw [if_neg]
        intro he
        exact hb (Finsupp.single_left_injective one_ne_zero he)
      · intro h
        exact absurd (Finset.mem_univ b0) h
    · rw [Finset.sum_eq_zero]
      · rw [← mul_sub, ← map_sub]
        by_cases h2 : I.degree = 0
        · rw [Finsupp.degree_eq_zero_iff] at h2
          rw [h2, monomialSum_zero, monomialSum_zero, sub_self, map_zero, mul_zero]
        · rw [(norm_monomialSubst_sub_lt h0 h0' hd I).2.2 J (by omega), mul_zero]
      · intro b _
        rw [if_neg]
        rintro rfl
        exact h1 (Finsupp.degree_single b 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, if_pos]
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finsupp.degree_single, hJ]
  omega

lemma support_linearForm_eq_univ (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (h : ∀ N, ∀ m, support (N + 1) (ε m - ε' m)) : ε = ε' := by
  funext m
  ext J
  have := h J.degree m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

theorem linearForm_unique (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (H : Fin j → series j K)
    (hL : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).det ≠ 0)
    (he : ∀ x, comparison ε (H x) = comparison ε' (H x)) : ε = ε' := by
  refine support_linearForm_eq_univ h0 h0' fun N => ?_
  induction N with
  | zero => exact fun m => support_linearForm_subset (support_linearForm_of_degree_one (h0 m)) (support_linearForm_of_degree_one (h0' m))
  | succ N ih =>
    intro m J hJ
    by_cases hJ' : J.degree < N + 1
    · exact ih m J hJ'
    have hJe : J.degree = N + 1 := by omega
    have hv : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).mulVec
        (fun b => coeff J (ε b - ε' b)) = 0 := by
      funext x
      have := isLinearMap_linearForm h0 h0' ih (H x) J hJe
      rw [he x, sub_self] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact this.symm
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hL hv) m

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
