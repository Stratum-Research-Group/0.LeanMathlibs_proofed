import Desingularization.SemistableReduction.LogChartAlgebra.TaylorChartData
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapAtPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

noncomputable def rescaleWeights : Q.TaylorVars → K := Sum.elim (fun _ => 1) (Sum.elim (fun j => (Q.L.y j)⁻¹) (fun _ => 1))

noncomputable def rescaledBaseChange : MvPowerSeries Q.TaylorVars k →+* MvPowerSeries Q.TaylorVars K :=
  (rescale Q.rescaleWeights).comp (MvPowerSeries.map (algebraMap k K))

theorem taylorMap_coordUnits_eq_mul (i : Q.TaylorVars) (hi : Q.isResidueVar i = false) :
    Units.map Q.τ.toRingHom.toMonoidHom (Q.coordUnits i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVars K).toMonoidHom (Q.coordUnits i) * Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.oneAddXUnit i) := by
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coe_oneAddXUnit, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [rescaledBaseChange, RingHom.comp_apply, map_add, map_one, map_X, map_add, map_one, RescaledTaylorMaps.rescale_X]
  rcases i with a | j | j
  · simp only [coordUnits, rescaleWeights, Sum.elim_inl]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.1 a]
  · simp only [coordUnits, rescaleWeights, Sum.elim_inr, Sum.elim_inl, Units.val_mk0]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.1 j, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Q.hy j)]
  · simp [isResidueVar] at hi

theorem taylorMap_laurentMonomial {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) :
    Q.τ (Q.laurentMonomial p) = C (Q.laurentMonomial p) * Q.rescaledBaseChange ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p : (MvPowerSeries Q.TaylorVars k)ˣ) : MvPowerSeries Q.TaylorVars k) := by
  have hu : Units.map Q.τ.toRingHom.toMonoidHom (∏ i, Q.coordUnits i ^ p i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVars K).toMonoidHom (∏ i, Q.coordUnits i ^ p i) *
        Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p) := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, ← mul_zpow]
    by_cases hi : Q.isResidueVar i = false
    · rw [Q.taylorMap_coordUnits_eq_mul i hi]
    · rcases i with a | j | j
      · simp [isResidueVar] at hi
      · simp [isResidueVar] at hi
      · rw [hp.2.2 j, zpow_zero, zpow_zero]
  have := congrArg Units.val hu
  rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map] at this
  exact this

theorem isMonomialExponent_yExponent (N : Q.TaylorVars →₀ ℕ) : Q.IsMonomialExponent (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have : (fun i => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N (Sum.inl i)) = 0 := by funext i; simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar]
    rw [this]; exact Q.L.Q.zero_mem
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar]
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar]

theorem laurentMonomial_mul_prod_rescaleWeights (N : Q.TaylorVars →₀ ℕ) : Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N) * (N.prod fun s e => Q.rescaleWeights s ^ e) = 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), laurentMonomial, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar, rescaleWeights]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar, rescaleWeights, coordUnits, Sum.elim_inr, Sum.elim_inl, if_true, Units.val_mk0, zpow_natCast, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Q.hy j))
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar, rescaleWeights, coordUnits]

theorem monomial_mul_hasseOperator_monomial {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) (N : Q.TaylorVars →₀ ℕ) :
    Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N) * Q.hasseOperator N (Q.monomial p) = algebraMap k Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.monomial p := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_hasseOperator, coe_monomial _ (Q.isMonomialExponent_yExponent N), coe_monomial _ hp, taylorMap_laurentMonomial _ hp,
    coeff_C_mul, rescaledBaseChange, RingHom.comp_apply, coeff_rescale, coeff_map]
  rw [show ((algebraMap k Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) : Q.R) : K) = algebraMap k K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) from rfl]
  have := Q.laurentMonomial_mul_prod_rescaleWeights N
  calc Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N) * (Q.laurentMonomial p * ((N.prod fun s e => Q.rescaleWeights s ^ e) * algebraMap k K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N)))
      = (Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar N) * (N.prod fun s e => Q.rescaleWeights s ^ e)) * (algebraMap k K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.laurentMonomial p) := by ring
    _ = _ := by rw [this, one_mul]

theorem scalar_eq_zero_of_exists_isResidueVar {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) (N : Q.TaylorVars →₀ ℕ) (hN : ∃ i, Q.isResidueVar i = true ∧ N i ≠ 0) :
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N : k) = 0 := by
  obtain ⟨i, hi, hNi⟩ := hN
  rcases i with a | j | j
  · simp [isResidueVar] at hi
  · simp [isResidueVar] at hi
  · exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_eq_zero p _ (hp.2.2 j) N hNi

theorem isMonomialExponent_single (i : Q.TaylorVars) (hi : Q.isParameterVar i = true) : Q.IsMonomialExponent (Pi.single i 1) := by
  rcases i with a | j | j
  · simp [isParameterVar] at hi
  · refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
    · have : (fun i' => (Pi.single (Sum.inr (Sum.inl j)) (1 : ℤ) : Q.TaylorVars → ℤ) (Sum.inl i')) = 0 := by
        funext i'; simp
      rw [this]; exact Q.L.Q.zero_mem
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp
  · simp [isParameterVar] at hi

noncomputable def yExponent (p : Q.TaylorVars → ℤ) : Q.TaylorVars →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if Q.isParameterVar i then (p i).toNat else 0)

theorem yExponent_yExponent_eq_ite {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p) = fun i => if Q.isParameterVar i then p i else 0 := by
  funext i
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar, yExponent, Sum.elim_inr, Sum.elim_inl, if_true]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, if_true]
    exact Int.toNat_of_nonneg (hp.2.1 j)
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isParameterVar]

theorem yExponent_spec {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) :
    Q.IsMonomialExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) ∧ (∀ i, Q.isParameterVar i = true → (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) i = 0) ∧
    Q.hasseOperator (Q.yExponent p) (Q.monomial p) = Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) ∧
    p = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p) + (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) := by
  have hv : Q.IsMonomialExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) := by
    rw [yExponent_yExponent_eq_ite _ hp]
    refine ⟨?_, fun j => ?_, fun j => ?_⟩
    · have : (fun i => (p - fun i => if Q.isParameterVar i = true then p i else 0) (Sum.inl i)) = fun i => p (Sum.inl i) := by
        funext i; simp [isParameterVar]
      rw [this]; exact hp.1
    · simp [isParameterVar]
    · simp [isParameterVar, hp.2.2 j]
  refine ⟨hv, fun i hi => by rw [yExponent_yExponent_eq_ite _ hp]; simp [hi], ?_, by abel⟩
  have hd := Q.monomial_mul_hasseOperator_monomial hp (Q.yExponent p)
  have hB : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p (Q.yExponent p) : k) = 1 := by
    have := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_yPart_eq_one (k := k) Q.isParameterVar p (fun i hi => by
      rcases i with a | j | j
      · simp [isParameterVar] at hi
      · exact hp.2.1 j
      · simp [isParameterVar] at hi)
    exact this
  rw [hB, map_one, one_mul] at hd
  have hsum : Q.monomial p = Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) * Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isParameterVar (Q.yExponent p)) := by
    rw [← Q.monomial_add (Q.isMonomialExponent_yExponent _) hv]; congr 1; abel
  apply mul_left_cancel₀ (Q.monomial_ne_zero (Q.isMonomialExponent_yExponent (Q.yExponent p)))
  rw [hd]
  exact hsum

end TaylorChartData
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
