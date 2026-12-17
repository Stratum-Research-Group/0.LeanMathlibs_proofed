import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_coord_pow_eq_teichmuller_mul {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (i : Fin n) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * W := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    exact ⟨w ^ C.α i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  · refine ⟨1, isUnit_one, ?_⟩
    rw [C.α_zero i hi, pow_zero, pow_zero, map_one, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  choose W hW he using _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_coord_pow_eq_teichmuller_mul hL
  refine ⟨∏ i, W i, Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    (fun i _ => hW i), ?_⟩
  rw [map_prod, map_prod]
  simp only [map_pow]
  rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib]
  simp only [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_extension_coord_pow_eq_algebraMap_mul {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (i : Fin n) :
    ∃ H : MvPowerSeries (Fin n) (WittVector p O),
      J (C.coord i) ^ C.α i =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ₀ i ^ C.α i)) * H := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, he⟩ := hL.1 i hi
    have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    refine ⟨(algebraMap (WittVector p O) _ w * (1 + MvPowerSeries.X i)) ^ C.α i, ?_⟩
    rw [hJ.2 i, hν, he]
    simp only [map_pow, map_mul]
    rw [← mul_pow]
    congr 1
    ring
  · exact ⟨1, by rw [C.α_zero i hi, pow_zero, pow_zero, map_one, map_one, mul_one]⟩

end

section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationAtLiftIsDistinguished_of_isDistinguishedSubTeichmuller {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished V n S := by
  intro C j τ₀ hL
  obtain ⟨W, -, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, hW, mul_assoc]
  exact hD _ _ hL.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationEqDistinguishedPowerSeries (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationEqDistinguishedPowerSeries V n S := by
  intro C j τ₀ J hL hJ
  choose H hH using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_extension_coord_pow_eq_algebraMap_mul hL hJ i
  refine ⟨(∏ i, H i) * J C.g, ?_⟩
  have e1 : ∏ i, algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p (τ₀ i ^ C.α i)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)) := by
    simp only [map_prod]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries]
  simp only [map_pow]
  simp only [map_pow] at hH e1
  rw [Finset.prod_congr rfl (fun i _ => hH i), Finset.prod_mul_distrib, e1, map_natCast]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballPointIsLiftAndChartDistEqRadius_of_isDistinguishedSubTeichmuller {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointIsLiftAndChartDistEqRadius V n S := by
  intro C j τ₀ J ε ψ hL hJ hψ
  have ht : ∀ i, (ψ.toRingHom.comp J) (C.coord i) =
      j (C.coord i) + j (C.logCoordOrOne i) * WittVector.teichmuller p (ε i) := by
    intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hJ.2 i, map_add, map_mul, ψ.commutes, ψ.commutes, hψ.2 i]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (ψ.toRingHom.comp J) τ₀ := by
    refine ⟨fun i hi => ?_, hL.2⟩
    obtain ⟨w, hw, he⟩ := hL.1 i hi
    have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    refine ⟨w * (1 + WittVector.teichmuller p (ε i)),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.isUnit_one_add_teichmuller V (ε i) (hψ.1 i)), ?_⟩
    rw [ht i, hν, he]
    ring
  refine ⟨hL', ?_⟩
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationAtLiftIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) hD C _ τ₀ hL'
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius
  congr 1
  funext i
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((ψ.toRingHom.comp J) (C.equation p)) (j (C.logCoordOrOne i)) ≠ 0 := by
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, he, hmul, htm, hunit w hw, mul_one]
      intro h0
      have hτ : τ₀ i = 0 := V.eq_zero _ h0
      apply hL.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hτ]; exact zero_pow (by have := C.α_pos i hi; omega))
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  rw [ht i, add_sub_cancel_left, hmul, htm, mul_comm, mul_div_assoc, div_self hne, mul_one]

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
