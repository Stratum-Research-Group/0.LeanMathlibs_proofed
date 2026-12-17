import Desingularization.SemistableReduction.LogChartAlgebra.NewtonApproximateRoot
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) [IsLocalRing Q.R]

noncomputable def taylorModW : Q.R →+* MvPowerSeries Q.TaylorVars Q.R := (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => Q.isResidueVar i = true)).comp Q.taylorRingHom

theorem coeff_taylorModW (f : Q.R) (N : Q.TaylorVars →₀ ℕ) :
    coeff N (Q.taylorModW f) = if (∀ i, Q.isResidueVar i = true → N i = 0) then Q.hasseOperator N f else 0 := by
  rw [taylorModW, RingHom.comp_apply, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_zeroVarsRingHom]; rfl

theorem taylorModW_algebraMap (c : k) : Q.taylorModW (algebraMap k Q.R c) = algebraMap k (MvPowerSeries Q.TaylorVars Q.R) c := by
  rw [taylorModW, RingHom.comp_apply, taylorRingHom_algebraMap, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, MvPowerSeries.algebraMap_apply]

theorem taylorModW_residueCoord (j : Fin Q.L.d) : Q.taylorModW ⟨Q.L.W j, Q.residueCoord_mem_subalgebra j⟩ = C ⟨Q.L.W j, Q.residueCoord_mem_subalgebra j⟩ := by
  classical
  ext N
  rw [coeff_taylorModW, coeff_C]
  have hτ := Q.hT.2.2 j
  split_ifs with h1 h2 h2
  · subst h2; rw [hasseOperator_zero]
  · rw [coe_hasseOperator, hτ, map_add, coeff_C, if_neg h2, zero_add, coeff_C_mul, coeff_X, if_neg, mul_zero]
    · rfl
    · intro h; have := h1 (Sum.inr (Sum.inr j)) rfl; rw [h, Finsupp.single_eq_same] at this; exact one_ne_zero this
  · exfalso; apply h1; subst h2; intro i _; rfl
  · rfl

theorem coeff_zero_taylorModW (f : Q.R) : coeff 0 (Q.taylorModW f) = f := by
  simp only [coeff_taylorModW, Finsupp.coe_zero, Pi.zero_apply, implies_true, if_true, hasseOperator_zero]

theorem parameterDegree_le_degree (N : Q.TaylorVars →₀ ℕ) : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yDegree Q.isParameterVar N ≤ N.degree := by
  rw [Finsupp.degree_eq_sum, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yDegree]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

theorem hasseOperator_mem_maximalIdeal_pow (q : MvPolynomial (Option (Fin Q.L.d)) k) (l : Q.R) (n : ℕ)
    (hq : MvPolynomial.aeval (Q.pointWithWCoords l) q ∈ maximalIdeal Q.R ^ n)
    (hu : IsUnit (MvPolynomial.aeval (Q.pointWithWCoords l) (MvPolynomial.pderiv none q))) :
    ∀ N : Q.TaylorVars →₀ ℕ, (∀ i, Q.isResidueVar i = true → N i = 0) → N ≠ 0 → Q.hasseOperator N l ∈ maximalIdeal Q.R ^ (n - N.degree) := by
  classical
  set F := Q.taylorModW l - C l with hF
  have hF0 : coeff 0 F = 0 := by rw [hF, map_sub, coeff_zero_taylorModW, coeff_zero_C, sub_self]
  have hCalg : ∀ c : k, (C : Q.R →+* MvPowerSeries Q.TaylorVars Q.R) (algebraMap k Q.R c) =
      algebraMap k (MvPowerSeries Q.TaylorVars Q.R) c := fun c => (MvPowerSeries.algebraMap_apply).symm
  obtain ⟨s, hs⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.exists_aeval_update_eq_add_pderiv_add_sq_mul q (fun o => (C : Q.R →+* MvPowerSeries Q.TaylorVars Q.R) (Q.pointWithWCoords l o)) none F
  have hupd : Function.update (fun o => (C : Q.R →+* MvPowerSeries Q.TaylorVars Q.R) (Q.pointWithWCoords l o)) none
      (C (Q.pointWithWCoords l none) + F) = fun o => Q.taylorModW (Q.pointWithWCoords l o) := by
    funext o; rcases o with _ | j
    · simp [hF, pointWithWCoords]
    · simp only [Function.update, reduceCtorEq, dite_false]
      exact (Q.taylorModW_residueCoord j).symm
  rw [hupd, ← ringHom_aeval_of_comp_algebraMap (k := k) Q.taylorModW Q.taylorModW_algebraMap, ← ringHom_aeval_of_comp_algebraMap (k := k) C hCalg (Q.pointWithWCoords l) q,
    ← ringHom_aeval_of_comp_algebraMap (k := k) C hCalg (Q.pointWithWCoords l) (MvPolynomial.pderiv none q)] at hs
  have hTq : ∀ N, coeff N (Q.taylorModW (MvPolynomial.aeval (Q.pointWithWCoords l) q)) ∈ maximalIdeal Q.R ^ (n - N.degree) := by
    intro N
    rw [coeff_taylorModW]
    split_ifs
    · have e1 := Q.parameterDegree_le_degree N
      have e2 : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yDegree Q.taylorSystem.isY N = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yDegree Q.isParameterVar N := rfl
      exact Ideal.pow_le_pow_right (by omega) (Q.taylorSystem.hasseDeriv_mem_maximalIdeal_pow_sub_yDegree n N _ hq)
    · exact Ideal.zero_mem _
  obtain ⟨v, hv⟩ := hu
  have key : ∀ d, ∀ N : Q.TaylorVars →₀ ℕ, N.degree = d → N ≠ 0 → coeff N F ∈ maximalIdeal Q.R ^ (n - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro N hNd hN0
      have h1 := hTq N
      rw [hs, map_add, map_add, coeff_C, if_neg hN0, zero_add, coeff_mul_C, hNd] at h1
      have h2 : coeff N (F ^ 2 * s) ∈ maximalIdeal Q.R ^ (n - d) := by
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun xy hxy => Ideal.mul_mem_right _ _ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        rw [pow_two, coeff_mul]
        refine Ideal.sum_mem _ fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        by_cases ha : ab.1 = 0
        · rw [ha, hF0, zero_mul]; exact Ideal.zero_mem _
        by_cases hb : ab.2 = 0
        · rw [hb, hF0, mul_zero]; exact Ideal.zero_mem _
        have hda := (Finsupp.degree_eq_zero_iff ab.1).not.2 ha
        have hdb := (Finsupp.degree_eq_zero_iff ab.2).not.2 hb
        have hdeg : ab.1.degree + ab.2.degree + xy.2.degree = d := by
          rw [← hNd, ← hxy, ← hab, map_add, map_add]
        have e1 := ih _ (by omega) ab.1 rfl ha
        have e2 := ih _ (by omega) ab.2 rfl hb
        have := Ideal.mul_mem_mul e1 e2
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      have h3 : coeff N F * (v : Q.R) ∈ maximalIdeal Q.R ^ (n - d) := by
        have := Ideal.sub_mem _ h1 h2
        rwa [← hv, add_sub_cancel_right] at this
      have : coeff N F = coeff N F * (v : Q.R) * ((v⁻¹ : Q.Rˣ) : Q.R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ h3
  intro N hW hN0
  have h := key _ N rfl hN0
  have : coeff N F = Q.hasseOperator N l := by
    rw [hF, map_sub, coeff_taylorModW, if_pos hW, coeff_C, if_neg hN0, sub_zero]
  rwa [this] at h

end TaylorChartData

theorem taylorApproximationProperty (k : Type u) [Field k] : TaylorApproximationProperty k := by
  intro K _ _ Q _ n u
  obtain ⟨q, hq1, hq2⟩ := Q.L.sep u u.2
  have h1 : MvPolynomial.aeval (Q.pointWithWCoords u) q ∈ maximalIdeal Q.R := by
    rw [TaylorChartData.mem_maximalIdeal_iff_mem_nonU, TaylorChartData.coe_aeval_pointWithWCoords]; exact hq1
  have h2 : IsUnit (MvPolynomial.aeval (Q.pointWithWCoords u) (MvPolynomial.pderiv none q)) := by
    rw [← Q.isU_iff, TaylorChartData.coe_aeval_pointWithWCoords]; exact hq2
  obtain ⟨l, hl, hql, hul⟩ := Q.newton_exists_approxRoot q u h1 h2 n
  refine ⟨l, hl, fun N hW hN0 => ?_⟩
  exact Ideal.pow_le_pow_right (by omega) (Q.hasseOperator_mem_maximalIdeal_pow q l (n + 1) hql hul N hW hN0)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
