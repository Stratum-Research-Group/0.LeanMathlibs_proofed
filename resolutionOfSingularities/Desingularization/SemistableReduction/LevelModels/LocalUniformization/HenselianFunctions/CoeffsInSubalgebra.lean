import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SimpleRootExtensionality
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def coeffsInSubalgebra (U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Subring (PowerSeries K) where
  carrier := {p | ∀ e, ((PowerSeries.coeff e p : K) : Ω) ∈ U}
  mul_mem' {a b} ha hb e := by
    change K.val (PowerSeries.coeff e (a * b)) ∈ U
    rw [PowerSeries.coeff_mul, map_sum]
    exact sum_mem fun x _ => by rw [map_mul]; exact mul_mem (ha _) (hb _)
  one_mem' e := by
    simp only [Set.mem_ofPred_eq, PowerSeries.coeff_one]
    split_ifs
    · simp [one_mem]
    · simp [zero_mem]
  add_mem' {a b} ha hb e := by
    simp only [Set.mem_ofPred_eq, map_add, IntermediateField.coe_add] at *; exact add_mem (ha e) (hb e)
  zero_mem' e := by simp [zero_mem]
  neg_mem' {a} ha e := by
    simp only [Set.mem_ofPred_eq, map_neg, IntermediateField.coe_neg] at *; exact neg_mem (ha e)

variable {D : ℕ}

theorem apply_aeval_fin_mem_coeffsInSubalgebra (U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (τ : K →ₐ[k] PowerSeries K) (tt : Fin D → K)
    (hτt : ∀ i, τ (tt i) ∈ coeffsInSubalgebra U) (p : MvPolynomial (Fin D) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :
    τ (MvPolynomial.aeval tt p) ∈ coeffsInSubalgebra U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k K]
    intro e
    have := LawPowerSeriesCoefficients.seriesCoeff_algebraMap τ e (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k c)
    simp only [seriesCoeff] at this
    rw [this]; split_ifs
    · rw [← IsScalarTower.algebraMap_apply]; exact U.algebraMap_mem c
    · exact zero_mem _
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hτt i)

theorem eval_mem_coeffsInSubalgebra (U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (P : Polynomial (PowerSeries K)) (hP : ∀ i, P.coeff i ∈ coeffsInSubalgebra U)
    (x : PowerSeries K) (hx : x ∈ coeffsInSubalgebra U) : P.eval x ∈ coeffsInSubalgebra U := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

theorem apply_root_mem_coeffsInSubalgebra (U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (τ : K →ₐ[k] PowerSeries K)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (tt : Fin D → K) (θ : K)
    (G : Polynomial (MvPolynomial (Fin D) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) (hτt : ∀ i, τ (tt i) ∈ coeffsInSubalgebra U) (hθU : (θ : Ω) ∈ U)
    (hroot : (evalCoeffs G tt).eval θ = 0) (hder0 : (Polynomial.derivative (evalCoeffs G tt)).eval θ ≠ 0)
    (hder : (((Polynomial.derivative (evalCoeffs G tt)).eval θ : K) : Ω)⁻¹ ∈ U) : τ θ ∈ coeffsInSubalgebra U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; exact hθU
  set a := τ θ with ha
  set a' : PowerSeries K := ((PowerSeries.trunc m a : Polynomial K) : PowerSeries K) with ha'
  have hca' : ∀ e, PowerSeries.coeff e a' = if e < m then PowerSeries.coeff e a else 0 := by
    intro e; rw [ha', Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  have hga' : a' ∈ coeffsInSubalgebra U := by
    intro e; rw [hca']; split_ifs with h
    · exact ih e h
    · simp [zero_mem]
  have hdiv : PowerSeries.X ^ m ∣ a - a' := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd; rw [map_sub, hca', if_pos hd, sub_self]
  obtain ⟨b, hb⟩ := hdiv
  have hab : a = a' + PowerSeries.X ^ m * b := by rw [← hb]; ring
  set Q : Polynomial (PowerSeries K) := (evalCoeffs G tt).map (τ : K →+* PowerSeries K) with hQ
  have hQa : Q.eval a = 0 := by
    rw [hQ, ha, Polynomial.eval_map]
    change Polynomial.eval₂ (τ : K →+* PowerSeries K) ((τ : K →+* PowerSeries K) θ) _ = 0
    rw [Polynomial.eval₂_at_apply, hroot, map_zero]
  have hQg : ∀ i, Q.coeff i ∈ coeffsInSubalgebra U := by
    intro i; rw [hQ, Polynomial.coeff_map, evalCoeffs, Polynomial.coeff_map]
    exact apply_aeval_fin_mem_coeffsInSubalgebra U τ tt hτt _
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion Q a' (PowerSeries.X ^ m * b)
  rw [← hab, hQa] at hc
  have hcc : PowerSeries.constantCoeff ((Polynomial.derivative Q).eval a') =
      (Polynomial.derivative (evalCoeffs G tt)).eval θ := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂]
    have h1 : (PowerSeries.constantCoeff).comp (τ : K →+* PowerSeries K) = RingHom.id K := by
      exact RingHom.ext fun f => hτ0 f
    have h2 : PowerSeries.constantCoeff a' = θ := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hca', if_pos hm,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, hτ0]
    rw [h1, h2]; rfl
  have hbm : PowerSeries.constantCoeff b = PowerSeries.coeff m a := by
    have := congrArg (PowerSeries.coeff m) hb
    rw [map_sub, hca', if_neg (lt_irrefl m), sub_zero, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact this.symm
  have hkey := congrArg (PowerSeries.coeff m) hc
  have e2 : PowerSeries.coeff m ((Polynomial.derivative Q).eval a' * (PowerSeries.X ^ m * b)) =
      (Polynomial.derivative (evalCoeffs G tt)).eval θ * PowerSeries.coeff m a := by
    rw [show (Polynomial.derivative Q).eval a' * (PowerSeries.X ^ m * b) =
      PowerSeries.X ^ m * ((Polynomial.derivative Q).eval a' * b) by ring,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, hcc, hbm]
  have e3 : PowerSeries.coeff m (c * (PowerSeries.X ^ m * b) ^ 2) = 0 := by
    rw [show c * (PowerSeries.X ^ m * b) ^ 2 = PowerSeries.X ^ m * (PowerSeries.X ^ m * (c * b ^ 2)) by ring,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [map_add, map_add, e2, e3, add_zero, map_zero] at hkey
  have hsol : PowerSeries.coeff m a = -((Polynomial.derivative (evalCoeffs G tt)).eval θ)⁻¹ * PowerSeries.coeff m (Q.eval a') := by
    apply mul_left_cancel₀ hder0
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hder0]
    linear_combination -hkey
  rw [hsol]
  simp only [IntermediateField.coe_mul, IntermediateField.coe_neg, IntermediateField.coe_inv]
  exact mul_mem (neg_mem hder) (eval_mem_coeffsInSubalgebra U Q hQg a' hga' m)

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
