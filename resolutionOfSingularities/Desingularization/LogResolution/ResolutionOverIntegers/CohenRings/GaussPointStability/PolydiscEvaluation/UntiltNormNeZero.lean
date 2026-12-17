import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem algebraMap_mk_ne_zero_of_untiltNorm_ne_zero (V : PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : IsDistinguished V ξ) (hx : untiltNorm V ξ x ≠ 0) :
    algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) ≠ 0 := by
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V ξ hξ).2.1
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => hx (((ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 x).mpr h)

theorem untiltNorm_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ 1 = 1 := by
  have := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 1
  rwa [map_one, map_one] at this

theorem untiltNorm_ne_zero_of_isUnit (V : PerfectCompleteValuation p O) {ξ w : WittVector p O} (hξ : IsDistinguished V ξ) (hw : IsUnit w) :
    untiltNorm V ξ w ≠ 0 := by
  obtain ⟨u, rfl⟩ := hw
  intro h
  have := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1 (u : WittVector p O) ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O)
  rw [Units.mul_inv, untiltNorm_one V hξ, h, zero_mul] at this
  exact one_ne_zero this

theorem v_coe_unit_ne_zero (V : PerfectCompleteValuation p O) (γ : Oˣ) : V.v (γ : O) ≠ 0 := by
  intro h
  have := V.v.map_mul (γ : O) ((γ⁻¹ : Oˣ) : O)
  rw [Units.mul_inv, V.v.map_one, h, zero_mul] at this
  exact one_ne_zero this

noncomputable def untiltNormMonoidHom (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : WittVector p O →* ℝ≥0 where
  toFun := untiltNorm V ξ
  map_one' := untiltNorm_one V hξ
  map_mul' := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1

theorem untiltNorm_eval_monomial_ne_zero (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ)
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J)
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ (ψ (J (∏ i, C.coord i ^ C.α i))) ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S C j τ J ε ψ hj hJ hψ).1
  change untiltNormMonoidHom V hξ (ψ (J (∏ i, C.coord i ^ C.α i))) ≠ 0
  simp only [map_prod, map_pow]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := h1 i hi
    have hτ : τ i ≠ 0 := fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)))
    apply pow_ne_zero
    change untiltNorm V ξ ((ψ.toRingHom.comp J) (C.coord i)) ≠ 0
    rw [he, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
    exact mul_ne_zero (fun h => hτ (V.eq_zero _ h)) (untiltNorm_ne_zero_of_isUnit V hξ hw)
  · rw [C.α_zero i hi, pow_zero]; exact one_ne_zero

theorem untiltNorm_teichmuller_mul_unit_ne_zero (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {b : O} (hb : b ≠ 0) (γ : Oˣ) :
    untiltNorm V ξ (WittVector.teichmuller p (b * γ)) ≠ 0 := by
  rw [(ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1, V.v.map_mul]
  exact mul_ne_zero (fun h => hb (V.eq_zero _ h)) (v_coe_unit_ne_zero V γ)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentSubalgebra
