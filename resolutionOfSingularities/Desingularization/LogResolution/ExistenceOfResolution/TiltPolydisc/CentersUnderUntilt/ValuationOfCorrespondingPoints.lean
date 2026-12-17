import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerDistinguishedElements
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfCorrespondingPoints
section
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_isTiltPoint {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) {l : Fin n} (hl : l ∈ C.xs) :
    τ (C.coord l) ≠ 0 := by
  intro h0
  apply h.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (by rw [h0, zero_pow (Nat.one_le_iff_ne_zero.1 (C.α_pos l hl))])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltNorm_coord_eq_of_corresponds {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ : S →+* O}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ)
    {l : Fin n} (hl : l ∈ C.xs) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord l)) = V.v (τ (C.coord l)) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hT := (hN _ hD).1 (τ (C.coord l))
  have hpos : 0 < V.v (τ (C.coord l)) :=
    pos_iff_ne_zero.2 (fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_isTiltPoint V hc.1 hl (V.eq_zero _ h0))
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord l) - WittVector.teichmuller p (τ (C.coord l)))
      < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (WittVector.teichmuller p (τ (C.coord l))) := by
    rw [hT]
    calc _ ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * V.v (τ (C.coord l)) := hc.2.1 l hl
      _ < 1 * V.v (τ (C.coord l)) := mul_lt_mul_of_pos_right hc.1.2 hpos
      _ = _ := one_mul _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V hN hD _ _ hlt, hT]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_corresponds {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ : S →+* O}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ)
    (s : S) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s) = 1) : V.v (τ s) = 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hmem : WittVector.teichmuller p (τ s) - j s ∈
      Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ), j (C.equation p)} : Set (WittVector p O)) := by
    have := (Ideal.neg_mem_iff
      (I := Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ), j (C.equation p)} : Set (WittVector p O)))).2
      (hc.2.2 s)
    rwa [neg_sub] at this
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (WittVector.teichmuller p (τ s) - j s) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) :=
    ((hN _ hD).2.2.2.1 _ _).2 hmem
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (WittVector.teichmuller p (τ s) - j s)
      < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s) := by
    rw [h1]; exact hle.trans_lt hc.1.2
  rw [← (hN _ hD).1 (τ s), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V hN hD _ _ hlt, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_sameCenter {τ σ : S →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ σ) (s : S) (h1 : V.v (τ s) = 1) :
    V.v (σ s) = 1 := by
  have e : σ s = τ s + (σ s - τ s) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h s), h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_coord_eq_of_tiltChartDist_lt_one {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ σ : S →+* O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ σ < 1) {l : Fin n} (hl : l ∈ C.xs)
    (hne : τ (C.coord l) ≠ 0) : V.v (σ (C.coord l)) = V.v (τ (C.coord l)) := by
  have hpos : 0 < V.v (τ (C.coord l)) := pos_iff_ne_zero.2 (fun h0 => hne (V.eq_zero _ h0))
  have hle : V.v (σ (C.coord l) - τ (C.coord l)) / V.v (τ (C.logCoordOrOne l)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ σ :=
    Finset.le_sup (f := fun i => V.v (σ (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i))) (Finset.mem_univ l)
  have hν : C.logCoordOrOne l = C.coord l := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hl]
  rw [hν] at hle
  have hlt : V.v (σ (C.coord l) - τ (C.coord l)) < V.v (τ (C.coord l)) := by
    have := hle.trans_lt hd
    rwa [div_lt_one hpos] at this
  have e : σ (C.coord l) = τ (C.coord l) + (σ (C.coord l) - τ (C.coord l)) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltNorm_teichmuller_eq {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {jT : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) τ jT) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p)) (jT s) = V.v (τ s) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hFF : jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p) = (p : WittVector p O) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart]
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (p : WittVector p O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm.isDistinguished_natCast V
  have hcc : WittVector.constantCoeff (jT s) = τ s := by rw [← hT.1]; rfl
  have hmem : jT s - WittVector.teichmuller p (τ s) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, hcc,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
  rw [hFF, (hN _ hD).2.2.2.2.2.2.1 _ _ hmem, (hN _ hD).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.lt_one_of_mul_le_of_lt_sq {d x b : ℝ≥0} (h1 : b * d ≤ x) (h2 : x < d ^ 2) (h3 : d ≤ 1) : b < 1 := by
  have hd : 0 < d := by
    rcases eq_or_lt_of_le (zero_le' : (0 : ℝ≥0) ≤ d) with h | h
    · rw [← h] at h2; simp at h2
    · exact h
  have h4 : b * d < 1 * d := by
    calc b * d ≤ x := h1
      _ < d ^ 2 := h2
      _ = d * d := sq d
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right h3 zero_le'
  exact lt_of_mul_lt_mul_right h4 zero_le'

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfCorrespondingPoints
