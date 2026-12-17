import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.CenterValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.SupportAndIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.UnitMonomialLifts
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.teichmuller_mul_unit_not_mem_span {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {c : O} (hc : c ≠ 0)
    {w : WittVector p O} (hw : IsUnit w) : WittVector.teichmuller p c * w ∉ Ideal.span {ξ} := by
  intro hm
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have h0 := (hN.2.2.2.2.1 _).2 hm
  rw [hN.2.1, hN.1] at h0
  obtain ⟨u, rfl⟩ := hw
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((u : WittVector p O) * (↑u⁻¹ : WittVector p O)) = 1 := by
    rw [Units.mul_inv]
    have := hN.1 1
    rwa [map_one, Vp.v.map_one] at this
  rw [hN.2.1] at h1
  rcases mul_eq_zero.1 h0 with h | h
  · exact hc (Vp.eq_zero c h)
  · rw [h, zero_mul] at h1
    exact zero_ne_one h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.exists_unit_monomial_lift {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) :
    ∃ w : WittVector p O, IsUnit w ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ i ^ C.α i) * w := by
  have hi : ∀ i, ∃ u : (WittVector p O)ˣ, j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ i ^ C.α i) * u := by
    intro i
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hx
      obtain ⟨u, rfl⟩ := hw
      exact ⟨u ^ C.α i, by rw [he, mul_pow, map_pow, Units.val_pow_eq_pow_val]⟩
    · exact ⟨1, by rw [C.α_zero i hx, pow_zero, pow_zero, map_one, Units.val_one, mul_one]⟩
  choose u hu using hi
  refine ⟨((∏ i, u i : (WittVector p O)ˣ) : WittVector p O), Units.isUnit _, ?_⟩
  rw [map_prod, Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hu i]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.UnitMonomialLifts
