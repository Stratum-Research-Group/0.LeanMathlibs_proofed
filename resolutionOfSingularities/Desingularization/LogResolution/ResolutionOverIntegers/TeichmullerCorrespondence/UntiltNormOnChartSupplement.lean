import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChartSupplement
section
open NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_of_logCoords {n : ℕ} {S : Type*} [CommRing S] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (γ : Fin n → ℕ)
    (hγ : ∀ i ∉ C.xs, γ i = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ γ i)) = ∏ i, V.v (τ₀ i) ^ γ i := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNormHom_apply V hN hξ, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNormHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNormHom_apply, (hN ξ hξ).1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  · rw [hγ i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_exponent {n : ℕ} {S : Type*} [CommRing S] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_of_logCoords V hN hξ hj C.α C.α_zero, map_prod]
  simp [map_pow]

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChartSupplement
