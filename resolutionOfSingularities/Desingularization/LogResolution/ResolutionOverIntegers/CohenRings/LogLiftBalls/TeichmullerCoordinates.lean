import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem exists_isUnit_coord_pow_eq_teichmuller_mul {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    (hL : IsLift V C j τ₀) (i : Fin n) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * W := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    exact ⟨w ^ C.α i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  · refine ⟨1, isUnit_one, ?_⟩
    rw [C.α_zero i hi, pow_zero, pow_zero, map_one, mul_one]

theorem exists_isUnit_prod_coord_pow_eq_teichmuller_mul {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    (hL : IsLift V C j τ₀) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  choose W hW he using exists_isUnit_coord_pow_eq_teichmuller_mul hL
  refine ⟨∏ i, W i, Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    (fun i _ => hW i), ?_⟩
  rw [map_prod, map_prod]
  simp only [map_pow]
  rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib]
  simp only [map_pow]

theorem exists_formalExpansion_coord_pow_eq_teichmuller_mul {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hL : IsLift V C j τ₀)
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (i : Fin n) :
    ∃ H : MvPowerSeries (Fin n) (WittVector p O),
      J (C.coord i) ^ C.α i =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ₀ i ^ C.α i)) * H := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, he⟩ := hL.1 i hi
    have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
    refine ⟨(algebraMap (WittVector p O) _ w * (1 + MvPowerSeries.X i)) ^ C.α i, ?_⟩
    rw [hJ.2 i, hν, he]
    simp only [map_pow, map_mul]
    rw [← mul_pow]
    congr 1
    ring
  · exact ⟨1, by rw [C.α_zero i hi, pow_zero, pow_zero, map_one, map_one, mul_one]⟩

theorem isUnit_one_add_teichmuller (V : PerfectCompleteValuation p O) (ε : O) (hε : V.v ε < 1) :
    IsUnit (1 + WittVector.teichmuller p ε) := by
  rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  have h0 : (1 + WittVector.teichmuller p ε : WittVector p O).coeff 0 = 1 + ε := by
    rw [← WittVector.constantCoeff_apply, map_add, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  rw [h0, UntiltLocalRing.isUnit_iff_v_eq_one V]
  rw [V.v.map_add_eq_of_lt_left (by rw [map_one]; exact hε), map_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller {V : PerfectCompleteValuation p O} (hD : IsDistinguishedSubTeichmuller V) : LiftEquationIsDistinguished V n S := by
  intro C j τ₀ hL
  obtain ⟨W, -, hW⟩ := exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, StrictLogChart.monomial, hW, mul_assoc]
  exact hD _ _ hL.2.2

theorem formalExpansionEquationIsDistinguishedSeries (V : PerfectCompleteValuation p O) : FormalExpansionEquationIsDistinguishedSeries V n S := by
  intro C j τ₀ J hL hJ
  choose H hH using fun i => exists_formalExpansion_coord_pow_eq_teichmuller_mul hL hJ i
  refine ⟨(∏ i, H i) * J C.g, ?_⟩
  have e1 : ∏ i, algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p (τ₀ i ^ C.α i)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)) := by
    simp only [map_prod]
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, StrictLogChart.monomial, map_prod, distinguishedPowerSeries]
  simp only [map_pow]
  simp only [map_pow] at hH e1
  rw [Finset.prod_congr rfl (fun i _ => hH i), Finset.prod_mul_distrib, e1, map_natCast]
  ring

theorem ballPointIsLiftWithDistEqRadius_of_untiltNormIsValuation {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) :
    BallPointIsLiftWithDistEqRadius V n S := by
  intro C j τ₀ J ε ψ hL hJ hψ
  have ht : ∀ i, (ψ.toRingHom.comp J) (C.coord i) =
      j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p (ε i) := by
    intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hJ.2 i, map_add, map_mul, ψ.commutes, ψ.commutes, hψ.2 i]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hL' : IsLift V C (ψ.toRingHom.comp J) τ₀ := by
    refine ⟨fun i hi => ?_, hL.2⟩
    obtain ⟨w, hw, he⟩ := hL.1 i hi
    have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
    refine ⟨w * (1 + WittVector.teichmuller p (ε i)),
      hw.mul (isUnit_one_add_teichmuller V (ε i) (hψ.1 i)), ?_⟩
    rw [ht i, hν, he]
    ring
  refine ⟨hL', ?_⟩
  have hξ := liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) hD C _ τ₀ hL'
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hξ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance ballRadius
  congr 1
  funext i
  have hne : untiltNorm V ((ψ.toRingHom.comp J) (C.definingEquation p)) (j (C.logFactor i)) ≠ 0 := by
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
      rw [hν, he, hmul, htm, hunit w hw, mul_one]
      intro h0
      have hτ : τ₀ i = 0 := V.eq_zero _ h0
      apply hL.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hτ]; exact zero_pow (by have := C.α_pos i hi; omega))
    · have hν : C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
      rw [hν, map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  rw [ht i, add_sub_cancel_left, hmul, htm, mul_comm, mul_div_assoc, div_self hne, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
