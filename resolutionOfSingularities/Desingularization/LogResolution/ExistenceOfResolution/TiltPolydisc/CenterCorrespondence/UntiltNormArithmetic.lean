import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.UntiltNormArithmetic
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_neg_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  have h := hN.2.1 (-1) y
  rw [neg_one_mul] at h
  rw [h]
  exact mul_le_of_le_one_left zero_le (hN.2.2.2.2.2.1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x y : WittVector p O}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) < 1 :=
  (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.1 x y).trans_lt (max_lt hx hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x y : WittVector p O}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ hx ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_neg_le V hξ y).trans_lt hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_mul_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) {y : WittVector p O}
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x * y) < 1 := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  rw [hN.2.1]
  exact (mul_le_of_le_one_left zero_le (hN.2.2.2.2.2.1 x)).trans_lt hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_distinguished_lt_one {ξ ξ' : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ' < 1 := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  obtain ⟨a, w, ha, -, rfl⟩ := hξ'
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ ?_ ?_
  · rw [hN.1]; exact ha
  · rw [mul_comm]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_mul_lt_one V hξ w hN.2.2.2.2.2.2.2.2.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_teichmuller_sub_lt_one_iff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a b : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p a - WittVector.teichmuller p b) < 1 ↔ V.v (a - b) < 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hξ a b 1 (by rw [map_one]; exact one_pos)
    (by rw [map_one]; exact V.le_one b)
  rw [map_one, div_one, div_one] at e
  have hp := (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  constructor
  · intro h
    have : max (V.v (a - b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)) < 1 := by
      rw [← e]; exact max_lt h hp
    exact (le_max_left _ _).trans_lt this
  · intro h
    have : max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p a - WittVector.teichmuller p b))
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)) < 1 := by
      rw [e]; exact max_lt h hp
    exact (le_max_left _ _).trans_lt this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_teichmuller_lt_one_of_sameCenter {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ σ : S →+* O}
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ σ)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j s - WittVector.teichmuller p (σ s)) < 1 := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  have e : j s - WittVector.teichmuller p (σ s) =
      (j s - WittVector.teichmuller p (τ s)) +
        (WittVector.teichmuller p (τ s) - WittVector.teichmuller p (σ s)) := by ring
  rw [e]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ ?_ ?_
  · obtain ⟨c₁, c₂, h⟩ := Ideal.mem_span_pair.1 (hc.2.2 s)
    rw [← h]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_mul_lt_one V hξ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_distinguished_lt_one V hξ hD))
    rw [hN.2.1, hN.1]
    exact (mul_le_of_le_one_left zero_le (hN.2.2.2.2.2.1 c₁)).trans_lt hc.1.2
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_teichmuller_sub_lt_one_iff V hξ]
    have := hsc s
    rwa [← neg_sub, Valuation.map_neg]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.UntiltNormArithmetic
