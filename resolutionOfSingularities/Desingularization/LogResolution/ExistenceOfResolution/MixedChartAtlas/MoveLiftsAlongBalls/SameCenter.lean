import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.ChartIsometry
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
section

section

open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isPointLift_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p CB C)
    {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (j.comp L.Φ) (fun i => ∏ l, τ l ^ L.a i l) := by
  have h1 : ∀ i ∈ CB.xs, ∃ w : WittVector p O, IsUnit w ∧
      (j.comp L.Φ) (CB.coord i) = WittVector.teichmuller p (∏ l, τ l ^ L.a i l) * w := by
    intro i hi
    have hfac : ∀ l, ∃ W : WittVector p O, IsUnit W ∧
        j (C.coord l) ^ L.a i l = WittVector.teichmuller p (τ l) ^ L.a i l * W := by
      intro l
      by_cases hl : l ∈ C.xs
      · obtain ⟨w, hw, he⟩ := hL.1 l hl
        exact ⟨w ^ L.a i l, hw.pow _, by rw [he, mul_pow]⟩
      · exact ⟨1, isUnit_one, by rw [L.a_zero i l hl, pow_zero, pow_zero, mul_one]⟩
    choose W hW using hfac
    refine ⟨(∏ l, W l) * j (L.u i),
      (IsUnit.prod_univ_iff.2 fun l => (hW l).1).mul ((L.u_unit i).map j), ?_⟩
    calc (j.comp L.Φ) (CB.coord i) = (∏ l, j (C.coord l) ^ L.a i l) * j (L.u i) := by
          rw [RingHom.comp_apply, L.hx i hi, map_mul, map_prod]; simp only [map_pow]
      _ = (∏ l, (WittVector.teichmuller p (τ l) ^ L.a i l * W l)) * j (L.u i) := by
          rw [Finset.prod_congr rfl (fun l _ => (hW l).2)]
      _ = WittVector.teichmuller p (∏ l, τ l ^ L.a i l) * ((∏ l, W l) * j (L.u i)) := by
          rw [Finset.prod_mul_distrib, map_prod]; simp only [map_pow]; ring
  have hvB : ∀ i, V.v (WittVector.constantCoeff (j (L.Φ (CB.coord i)))) ^ CB.α i
      = V.v (∏ l, τ l ^ L.a i l) ^ CB.α i := by
    intro i
    by_cases hi : i ∈ CB.xs
    · obtain ⟨w, hw, he⟩ := h1 i hi
      rw [RingHom.comp_apply] at he
      rw [he, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_eq_one_of_isUnit V (hw.map _), mul_one]
    · rw [CB.α_zero i hi, pow_zero, pow_zero]
  have hvC : ∀ l, V.v (WittVector.constantCoeff (j (C.coord l))) ^ C.α l = V.v (τ l) ^ C.α l := by
    intro l
    by_cases hl : l ∈ C.xs
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq V C hL hl]
    · rw [C.α_zero l hl, pow_zero, pow_zero]
  have heq := congrArg (fun x => V.v (WittVector.constantCoeff (j x))) L.hπ
  simp only [map_mul, map_prod, map_pow] at heq
  rw [Finset.prod_congr rfl (fun i _ => hvB i), Finset.prod_congr rfl (fun l _ => hvC l),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_eq_one_of_isUnit V ((L.wπ_unit.map j).map _), mul_one] at heq
  have hv : V.v (∏ i, (∏ l, τ l ^ L.a i l) ^ CB.α i) = V.v (∏ l, τ l ^ C.α l) := by
    simp only [map_prod, map_pow] at heq ⊢
    exact heq
  refine ⟨h1, fun h => hL.2.1 (V.eq_zero _ (by rw [← hv, h, map_zero])), by rw [hv]; exact hL.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_symm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j j' : S →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' j := fun s => by
  rw [← neg_sub, map_neg, Valuation.map_neg]; exact h s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_trans (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j j' j'' : S →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j')
    (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' j'') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j'' := fun s => by
  rw [show j'' s - j s = (j'' s - j' s) + (j' s - j s) by ring, map_add]
  exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt (h' s) (h s))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
