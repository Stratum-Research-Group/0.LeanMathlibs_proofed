import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SectionEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UntiltNormArithmetic
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.teichmuller_sub_sub_mem_span_p (b a : O) :
    WittVector.teichmuller p b - WittVector.teichmuller p a - WittVector.teichmuller p (b - a)
      ∈ Ideal.span {(p : WittVector p O)} := by
  rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  change WittVector.constantCoeff
    (WittVector.teichmuller p b - WittVector.teichmuller p a - WittVector.teichmuller p (b - a)) = 0
  rw [map_sub, map_sub]
  change (WittVector.teichmuller p b).coeff 0 - (WittVector.teichmuller p a).coeff 0
    - (WittVector.teichmuller p (b - a)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero]
  ring

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_neg V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_le_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ 1 :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c) = V.v c :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).1 c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x * y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul V hξ]
  exact mul_le_of_le_one_left (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_le_one V hξ x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_distinguished_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ξ' : WittVector p O}
    (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ' < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := h'
  have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) < 1 :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.2
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V hξ _ _).trans_lt (max_lt ?_ ?_)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hξ]; exact ha
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul V hξ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_le_one V hξ w)) hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_sub_lt_one_of_untiltNorm_teichmuller_sub {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c b : O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - WittVector.teichmuller p b) < 1) :
    V.v (c - b) < 1 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.teichmuller_sub_sub_mem_span_p c b)
  have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) < 1 :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.2
  have e : WittVector.teichmuller p (c - b)
      = (WittVector.teichmuller p c - WittVector.teichmuller p b) + -(w * (p : WittVector p O)) := by
    rw [hw]; ring
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hξ, e]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V hξ _ _).trans_lt (max_lt h ?_)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V hξ]
  exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul_le V hξ _ _) hp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_lt_one_iff_of_sub_lt_one {G : Type*} [AddCommGroup G] (N : G → ℝ≥0)
    (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hneg : ∀ x, N (-x) = N x) {a b : G} (h : N (a - b) < 1) : N a < 1 ↔ N b < 1 := by
  constructor
  · intro ha
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd b a 0
    rw [sub_zero, sub_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg] at this
    exact this.trans_lt (max_lt h ha)
  · intro hb
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd a b 0
    rw [sub_zero, sub_zero] at this
    exact this.trans_lt (max_lt h hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UntiltNormArithmetic
