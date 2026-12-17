import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.UntiltNormOfMonomials
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≠ 0) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ x) ≠ 0 := by
  haveI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.1
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => hx (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 x).mpr h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ 1 = 1 := by
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 1
  rwa [map_one, map_one] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_ne_zero_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ w : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hw : IsUnit w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ w ≠ 0 := by
  obtain ⟨u, rfl⟩ := hw
  intro h
  have key := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1 (u : WittVector p O)
    ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O)
  rw [Units.mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_one V hξ, h, zero_mul] at key
  exact one_ne_zero key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.v_coe_unit_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (γ : Oˣ) : V.v (γ : O) ≠ 0 := by
  intro h
  have key := V.v.map_mul (γ : O) ((γ⁻¹ : Oˣ) : O)
  rw [Units.mul_inv, V.v.map_one, h, zero_mul] at key
  exact one_ne_zero key

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNormMonoidHom (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : WittVector p O →* ℝ≥0 where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ
  map_one' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_one V hξ
  map_mul' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_eval_monomial_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J)
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (ψ (J (∏ i, C.coord i ^ C.α i))) ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C j τ J ε ψ hj hJ hψ).1
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNormMonoidHom V hξ (ψ (J (∏ i, C.coord i ^ C.α i))) ≠ 0
  simp only [map_prod, map_pow]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := h1 i hi
    have hτ : τ i ≠ 0 := fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)))
    apply pow_ne_zero
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((ψ.toRingHom.comp J) (C.coord i)) ≠ 0
    rw [he, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
    exact mul_ne_zero (fun h => hτ (V.eq_zero _ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_ne_zero_of_isUnit V hξ hw)
  · rw [C.α_zero i hi, pow_zero]
    exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_teichmuller_mul_unit_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {b : O} (hb : b ≠ 0) (γ : Oˣ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p (b * γ)) ≠ 0 := by
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1, V.v.map_mul]
  exact mul_ne_zero (fun h => hb (V.eq_zero _ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.v_coe_unit_ne_zero V γ)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.UntiltNormOfMonomials
