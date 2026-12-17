import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.ChartDistanceCoordinates
section

open NNReal

universe u w w₀

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltNorm_teichmuller_sub (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ ξ' : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ')
    (x x₂ w w₂ : WittVector p O) (τ τ₂ : O) (hw : IsUnit w) (hw₂ : IsUnit w₂)
    (hx : x = WittVector.teichmuller p τ * w) (hx₂ : x₂ = WittVector.teichmuller p τ₂ * w₂)
    (hτ : τ ≠ 0) (hd : x₂ - x ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x ∧ 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (x₂ - x) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  obtain ⟨htm, hmul, -, -, hzero, -, hcong, -, -, hunit, -⟩ := hN ξ hξ
  obtain ⟨htm', hmul', -, -, -, hle1', -, -, -, hunit', -⟩ := hN ξ' hξ'
  have hτ0 : V.v τ ≠ 0 := fun h => hτ (V.eq_zero _ h)
  have hττ : V.v τ₂ = V.v τ := by
    have := hcong _ _ hd
    rwa [hx, hx₂, hmul, hmul, htm, htm, hunit _ hw, hunit _ hw₂, mul_one, mul_one] at this
  obtain ⟨e, he⟩ := V.dvd_of_le τ₂ τ hττ.le
  have hdiff : x₂ - x = WittVector.teichmuller p τ *
      (WittVector.teichmuller p e * w₂ - w) := by
    rw [hx, hx₂, he, map_mul]; ring
  have hz : WittVector.teichmuller p e * w₂ - w ∈ Ideal.span {ξ} := by
    have hm : WittVector.teichmuller p τ * (WittVector.teichmuller p e * w₂ - w) ∈
        Ideal.span {ξ} := by
      rw [← hdiff]; exact hd
    have h0 := (hzero _).2 hm
    rw [hmul, htm] at h0
    exact (hzero _).1 ((mul_eq_zero.1 h0).resolve_left hτ0)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hx₂, hmul', hmul', htm', htm', hunit' _ hw, hunit' _ hw₂, hττ]
  · rw [hx, hmul', htm', hunit' _ hw, mul_one]; exact pos_iff_ne_zero.2 hτ0
  · rw [hdiff, ← hz, hmul', hmul', hx, hmul', htm', hunit' _ hw, mul_one]
    calc _ ≤ V.v τ * (1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ) := by gcongr; exact hle1' z
      _ = _ := by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.sup_univ_reindex {n n₀ : ℕ} (e : Fin n ≃ Fin n₀) (f : Fin n₀ → ℝ≥0) :
    (Finset.univ.sup f) = Finset.univ.sup (fun i => f (e i)) := by
  rw [← Finset.map_univ_equiv e, Finset.sup_map]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.chartDist_eq_of_coords (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {n n₀ : ℕ} {S : Type w} {S₀ : Type w₀}
    [CommRing S] [CommRing S₀] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₀ S₀) (e : Fin n ≃ Fin n₀)
    (hxs : ∀ i, i ∈ C.xs ↔ e i ∈ C₀.xs) (j j' : S →+* WittVector p O)
    (j₀ j₀' : S₀ →+* WittVector p O) (τ τ' : Fin n → O)
    (τ₀ τ₀' : Fin n₀ → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ') (hj₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₀ j₀ τ₀)
    (hj₀' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₀ j₀' τ₀')
    (hξ' : Ideal.span {j' (C.equation p)} = Ideal.span {j₀' (C₀.equation p)})
    (ht : ∀ i, j (C.coord i) - j₀ (C₀.coord (e i)) ∈ Ideal.span {j₀ (C₀.equation p)})
    (ht' : ∀ i, j' (C.coord i) - j₀' (C₀.coord (e i)) ∈ Ideal.span {j₀' (C₀.equation p)})
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₀ j₀') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C₀ j₀ j₀' < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C₀ j₀ j₀' := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n₀ S₀ C₀ j₀ τ₀ hj₀
  have hξ'd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n₀ S₀ C₀ j₀' τ₀' hj₀'
  have hB := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist V n₀ S₀ hAC C₀ j₀ j₀' τ₀ τ₀' hj₀ hj₀' hSC hd
  set ξ := j₀ (C₀.equation p) with hξdef
  set ξ' := j₀' (C₀.equation p) with hξ'def
  obtain ⟨-, -, hadd', -, -, hle1', hcong', -, -, hunit', -⟩ := hN ξ' hξ'd
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hξ'
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hB ⊢
  rw [hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.sup_univ_reindex e]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.sup_univ_reindex e] at hB
  have hD : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.logCoordOrOne i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀ (C₀.logCoordOrOne (e i))) ∧
      0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀ (C₀.logCoordOrOne (e i))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.coord i) - j₀ (C₀.coord (e i))) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀ (C₀.logCoordOrOne (e i))) := by
    intro i
    by_cases hi : i ∈ C.xs
    · have hi₀ : e i ∈ C₀.xs := (hxs i).1 hi
      have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      have hν₀ : C₀.logCoordOrOne (e i) = C₀.coord (e i) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi₀]
      rw [hν, hν₀]
      obtain ⟨w, hw, hjt⟩ := hj.1 i hi
      obtain ⟨w₀, hw₀, hj₀t⟩ := hj₀.1 (e i) hi₀
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltNorm_teichmuller_sub V hN hξ hξ'd _ _ _ _ _ _ hw₀ hw hj₀t hjt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.ne_zero_of_mem_logCoords V hj₀ hi₀) (ht i)
    · have hi₀ : e i ∉ C₀.xs := fun h => hi ((hxs i).2 h)
      have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      have hν₀ : C₀.logCoordOrOne (e i) = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi₀]
      rw [hν, hν₀, map_one, map_one, hunit' 1 isUnit_one]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (ht i)
      refine ⟨rfl, one_pos, ?_⟩
      rw [← hz, (hN ξ' hξ'd).2.1, mul_one]
      calc _ ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ := by gcongr; exact hle1' z
        _ = _ := one_mul _
  have hfun : (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.logCoordOrOne i))) =
      fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀ (C₀.logCoordOrOne (e i))) := by
    funext i; rw [(hD i).1]
  rw [hfun]
  have hsw : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀' (C₀.coord (e i)) - j (C.coord i)) := by
    intro i
    apply hcong'
    rw [show j' (C.coord i) - j (C.coord i) - (j₀' (C₀.coord (e i)) - j (C.coord i)) =
      j' (C.coord i) - j₀' (C₀.coord (e i)) by ring]
    exact ht' i
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.sup_div_eq_of_le_max (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀' (C₀.coord (e i)) - j₀ (C₀.coord (e i))))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀ (C₀.logCoordOrOne (e i))))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.coord i) - j₀ (C₀.coord (e i)))) _ hj₀.2.2 (fun i => (hD i).2.1)
    (fun i => ((hD i).2.2).trans (mul_le_mul_of_nonneg_right hB zero_le)) (fun i => ?_) (fun i => ?_)
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) ≤ _
    rw [hsw i, show j₀' (C₀.coord (e i)) - j (C.coord i) =
      (j₀' (C₀.coord (e i)) - j₀ (C₀.coord (e i))) - (j (C.coord i) - j₀ (C₀.coord (e i))) by ring]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_sub_le_max V hN hξ'd _ _
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₀' (C₀.coord (e i)) - j₀ (C₀.coord (e i))) ≤
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j' (C.coord i) - j (C.coord i))) _
    rw [hsw i, show j₀' (C₀.coord (e i)) - j₀ (C₀.coord (e i)) =
      (j₀' (C₀.coord (e i)) - j (C.coord i)) + (j (C.coord i) - j₀ (C₀.coord (e i))) by ring]
    exact hadd' _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.ChartDistanceCoordinates
