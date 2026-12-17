import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem exists_isUnit_coord_pow_eq_teichmuller_mul (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧ j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w)
    (i : Fin n) :
    ∃ w : WittVector p O, IsUnit w ∧ j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * w := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hL i hi
    exact ⟨w ^ C.α i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  · exact ⟨1, isUnit_one, by rw [C.α_zero i hi]; simp⟩

theorem exists_isUnit_monomial_eq_teichmuller_prod_mul {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : IsLift V C j τ₀) :
    ∃ W : WittVector p O, IsUnit W ∧ j C.monomial = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  choose W hW he using exists_isUnit_coord_pow_eq_teichmuller_mul C j τ₀ hL.1
  refine ⟨∏ i, W i, Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    (fun i _ => hW i), ?_⟩
  rw [StrictLogChart.monomial, map_prod, map_prod]
  simp only [map_pow]
  rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib]
  simp only [map_pow]

theorem liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller {V : PerfectCompleteValuation p O} (hD : IsDistinguishedSubTeichmuller V) : LiftEquationIsDistinguished V n S := by
  intro C j τ₀ hL
  obtain ⟨W, -, hW⟩ := exists_isUnit_monomial_eq_teichmuller_prod_mul hL
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, hW, mul_assoc]
  exact hD _ _ hL.2.2

theorem exists_formalExpansionMap_coord_pow_eq_teichmuller_mul {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hL : IsLift V C j τ₀) (hJ : IsFormalExpansionMap C j J)
    (i : Fin n) : ∃ H : MvPowerSeries (Fin n) (WittVector p O),
      J (C.coord i) ^ C.α i = algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ₀ i ^ C.α i)) * H := by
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

theorem formalExpansionEquationIsDistinguishedSeries (V : PerfectCompleteValuation p O) : FormalExpansionEquationIsDistinguishedSeries V n S := by
  intro C j τ₀ J hL hJ
  choose H hH using fun i => exists_formalExpansionMap_coord_pow_eq_teichmuller_mul hL hJ i
  refine ⟨(∏ i, H i) * J C.g, ?_⟩
  have e1 : ∏ i, algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p (τ₀ i ^ C.α i)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)) := by
    simp only [map_prod]
  rw [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast, map_prod, distinguishedPowerSeries]
  simp only [map_pow]
  simp only [map_pow] at hH e1
  rw [Finset.prod_congr rfl (fun i _ => hH i), Finset.prod_mul_distrib, e1, map_natCast]
  ring

theorem comp_formalExpansionMap_coord_eq (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : IsFormalExpansionMap C j J)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) {V : PerfectCompleteValuation p O}
    {ε : Fin n → O} (hψ : IsOpenUnitBallPoint V ε ψ) (i : Fin n) :
    ψ (J (C.coord i)) = j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p (ε i) := by
  rw [hG.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hψ.2 i]; rfl

theorem isLift_comp_formalExpansionMap (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : IsFormalExpansionMap C j J)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) {ε : Fin n → O}
    (hψ : IsOpenUnitBallPoint V ε ψ) (hL : IsLift V C j τ₀) : IsLift V C (ψ.toRingHom.comp J) τ₀ := by
  refine ⟨fun i hi => ?_, hL.2.1, hL.2.2⟩
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p (ε i)),
    hw.mul (CoordinatePower.isUnit_one_add_teichmuller V (ε i) (hψ.1 i)), ?_⟩
  show ψ (J (C.coord i)) = _
  rw [comp_formalExpansionMap_coord_eq C j J hG ψ hψ i, StrictLogChart.logFactor, if_pos hi, he]; ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates
