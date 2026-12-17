import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowTruncation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.TeichmullerDifferences
open scoped BigOperators
open NNReal
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_teichmuller_sub_one_eq_add_p_mul (c : O) : ∃ w : WittVector p O,
    WittVector.teichmuller p c - 1 = WittVector.teichmuller p (c - 1) + (p : WittVector p O) * w := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation.sub_teichmuller_coeff_zero_mem_span_p (WittVector.teichmuller p c - 1)
  have hc : (WittVector.teichmuller p c - 1).coeff 0 = c - 1 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  rw [hc] at h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨w, by rw [mul_comm, hw]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_mk_of_sub_mem_span_singleton {ξ x y : WittVector p O} (h : x - y ∈ Ideal.span {ξ}) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x = Ideal.Quotient.mk (Ideal.span {ξ}) y :=
  Ideal.Quotient.eq.2 h

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
include hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_neg (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨-, h2, -, -, -, -, -, -, -, h10, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [show -x = (-1) * x by ring, h2, h10 _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_add_lt_one {a b : WittVector p O} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a < 1) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a + b) < 1 := by
  obtain ⟨-, -, h3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  exact lt_of_le_of_lt (h3 a b) (max_lt ha hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_sub_lt_one {a b : WittVector p O} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a < 1) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_add_lt_one V hξ ha (by rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_neg V hξ])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_one_add_eq_one {x : WittVector p O} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (1 + x) = 1 := by
  obtain ⟨-, -, h3, -, -, h6, -, -, -, h10, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm (h6 _)
  have h := h3 (1 + x) (-x)
  rw [show 1 + x + -x = 1 by ring, h10 _ isUnit_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_neg V hξ] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_p_mul_lt_one (w : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((p : WittVector p O) * w) < 1 := by
  obtain ⟨-, h2, -, -, -, h6, -, -, -, -, h11⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [h2]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (h6 w)) h11

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_teichmuller_sub_one_lt_one_iff (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - 1) < 1 ↔ V.v (c - 1) < 1 := by
  obtain ⟨h1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_teichmuller_sub_one_eq_add_p_mul (p := p) c
  constructor
  · intro h
    have h' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_sub_lt_one V hξ h (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_p_mul_lt_one V hξ w)
    rwa [hw, add_sub_cancel_right, h1] at h'
  · intro h
    rw [hw]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_add_lt_one V hξ (by rwa [h1]) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_p_mul_lt_one V hξ w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_unit_mk_teichmuller_eq_one_add_teichmuller (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (x : O) (hx : V.v x < 1) : ∃ γ : Oˣ, V.v ((γ : O) - 1) < 1 ∧
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (γ : O)) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (1 + WittVector.teichmuller p x) := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac ξ hξ (1 + WittVector.teichmuller p x)
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c) = 1 := by
    rw [← h7 _ _ hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_one_add_eq_one V hξ (by rwa [h1])]
  rw [h1] at hn
  have hu : IsUnit c := isUnit_of_dvd_one (V.dvd_of_le 1 c (by rw [hn, map_one]))
  refine ⟨hu.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_teichmuller_sub_one_lt_one_iff V hξ]
    have : WittVector.teichmuller p c - 1 - WittVector.teichmuller p x ∈ Ideal.span {ξ} := by
      have := (Ideal.neg_mem_iff _).2 hc
      rwa [show -(1 + WittVector.teichmuller p x - WittVector.teichmuller p c) =
        WittVector.teichmuller p c - 1 - WittVector.teichmuller p x by ring] at this
    rw [h7 _ _ this, h1]
    exact hx
  · rw [IsUnit.unit_spec]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_mk_of_sub_mem_span_singleton hc).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_mk_teichmuller_eq_one_add_teichmuller (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (γ : O) (hγ : V.v (γ - 1) < 1) : ∃ x : O, V.v x < 1 ∧
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p γ) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (1 + WittVector.teichmuller p x) := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac ξ hξ (WittVector.teichmuller p γ - 1)
  refine ⟨c, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_mk_of_sub_mem_span_singleton (by rwa [show WittVector.teichmuller p γ - (1 + WittVector.teichmuller p c) =
    WittVector.teichmuller p γ - 1 - WittVector.teichmuller p c by ring])⟩
  rw [← h1, ← h7 _ _ hc]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.untiltNorm_teichmuller_sub_one_lt_one_iff V hξ γ).2 hγ
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.TeichmullerDifferences
