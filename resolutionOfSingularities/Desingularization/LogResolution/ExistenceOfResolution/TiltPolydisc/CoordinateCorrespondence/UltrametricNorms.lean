import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointCenter.UntiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
section
open NNReal
universe u

section
variable {G : Type*} [AddCommGroup G]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (x y z : G) :
    N (x - z) ≤ max (N (x - y)) (N (y - z)) := by
  have h := hadd (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm (N : G → ℝ≥0) (hneg : ∀ x, N (-x) = N x) (x y : G) : N (x - y) = N (y - x) := by
  rw [← hneg, neg_sub]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    {a a' : G} (h : N (a' - a) < N a) : N a' = N a := by
  have h1 : N a' ≤ max (N (a' - a)) (N a) := by
    have h0 := hadd (a' - a) a
    rwa [sub_add_cancel] at h0
  have h2 : N a ≤ max (N (a - a')) (N a') := by
    have h0 := hadd (a - a') a'
    rwa [sub_add_cancel] at h0
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h4 | h4
    · exact absurd h4 (not_le.2 h)
    · exact h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_iff_of_close_left (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    {x c : G} (hxc : N (x - c) < N c) (b : G) : N (x - b) < N b ↔ N (c - b) < N b := by
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg hxc
  constructor
  · intro h
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg h
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd c x b).trans_lt (max_lt ?_ h)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg, ← hb, hx]
    exact hxc
  · intro h
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg h
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd x c b).trans_lt (max_lt ?_ h)
    rw [← hb]
    exact hxc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.exists_common_close_iff (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    (hzero : N 0 = 0) (cP cQ : G) :
    (∃ b, N (cP - b) < N b ∧ N (cQ - b) < N b) ↔ N (cQ - cP) < N cP := by
  constructor
  · rintro ⟨b, hP, hQ⟩
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg hP
    rw [hb]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd cQ b cP).trans_lt (max_lt hQ ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg]
    exact hP
  · intro h
    refine ⟨cP, ?_, h⟩
    rw [sub_self, hzero]
    exact lt_of_le_of_lt (by positivity) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_of_close (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    {cP cQ dP dQ : G} (hP : N (dP - cP) < N cP) (hQ : N (dQ - cQ) < N cQ) (h : N (cQ - cP) < N cP) :
    N (dQ - dP) < N dP := by
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg hP
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg h
  rw [e1]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd dQ cQ dP).trans_lt (max_lt (by rw [← e2]; exact hQ) ?_)
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_le_max N hadd cQ cP dP).trans_lt (max_lt h ?_)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg]
  exact hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_iff_of_close (N : G → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    {cP cQ dP dQ : G} (hP : N (dP - cP) < N cP) (hQ : N (dQ - cQ) < N cQ) :
    N (cQ - cP) < N cP ↔ N (dQ - dP) < N dP := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_of_close N hadd hneg hP hQ, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_of_close N hadd hneg ?_ ?_ h⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg hP]
    exact hP
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N hneg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N hadd hneg hQ]
    exact hQ
end

section
variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_mul_unit_sub_lt_iff (N : R → ℝ≥0) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    (hmul : ∀ x y, N (x * y) = N x * N y) {dP dQ uP uQ : R} (huP : N uP = 1) (huQ : N uQ = 1)
    (hu : N (uQ - uP) < 1) : N (dQ * uQ - dP * uP) < N (dP * uP) ↔ N (dQ - dP) < N dP := by
  rw [hmul, huP, mul_one]
  have e : dQ * uQ - dP * uP = (dQ - dP) * uQ + dP * (uQ - uP) := by ring
  have e' : (dQ - dP) * uQ = (dQ * uQ - dP * uP) + -(dP * (uQ - uP)) := by ring
  constructor
  · intro h
    have hpos : 0 < N dP := lt_of_le_of_lt (by positivity) h
    have h0 := hadd (dQ * uQ - dP * uP) (-(dP * (uQ - uP)))
    rw [← e', hmul, huQ, mul_one, hneg, hmul] at h0
    refine h0.trans_lt (max_lt h ?_)
    calc N dP * N (uQ - uP) < N dP * 1 := mul_lt_mul_of_pos_left hu hpos
      _ = N dP := mul_one _
  · intro h
    have hpos : 0 < N dP := lt_of_le_of_lt (by positivity) h
    rw [e]
    refine (hadd _ _).trans_lt (max_lt ?_ ?_)
    · rw [hmul, huQ, mul_one]
      exact h
    · rw [hmul]
      calc N dP * N (uQ - uP) < N dP * 1 := mul_lt_mul_of_pos_left hu hpos
        _ = N dP := mul_one _
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller_sub_lt_iff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c b : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - WittVector.teichmuller p b) < V.v b ↔
      V.v (c - b) < V.v b := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  by_cases hb : V.v b = 0
  · rw [hb]; simp
  have hbp : 0 < V.v b := pos_iff_ne_zero.2 hb
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hξ c b b hbp le_rfl
  have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) < 1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  constructor
  · intro h
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - WittVector.teichmuller p b) / V.v b < 1 :=
      (div_lt_one hbp).2 h
    have h2 : max (V.v (c - b) / V.v b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)) < 1 := by
      rw [← key]; exact max_lt h1 hp
    exact (div_lt_one hbp).1 (lt_of_le_of_lt (le_max_left _ _) h2)
  · intro h
    have h1 : V.v (c - b) / V.v b < 1 := (div_lt_one hbp).2 h
    have h2 : max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - WittVector.teichmuller p b) / V.v b)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O)) < 1 := by
      rw [key]; exact max_lt h1 hp
    exact (div_lt_one hbp).1 (lt_of_le_of_lt (le_max_left _ _) h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_teichmuller_sub {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c b : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) -
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c - WittVector.teichmuller p b) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  rw [← map_sub, ← map_sub, h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_teichmuller {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (d : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p d))) =
      V.v d := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  rw [h6, h1]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 d

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.isCloseToTeichmuller_iff (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {x : K} (hx : x ∈ X.R) {c : O}
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V X.ξ (X.η ⟨x, hx⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c)
    (b : O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsCloseToTeichmuller X x b ↔ V.v (c - b) < V.v b := by
  obtain ⟨-, -, -, hadd, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V X.ξ X.dist
  have hsw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_iff_of_close_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V X.ξ) hadd (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointCenter.untilt_field_norm_neg V X.dist) (x := X.η ⟨x, hx⟩)
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_teichmuller V X.dist]; exact hc)
    (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)
      (Ideal.Quotient.mk (Ideal.span {X.ξ}) (WittVector.teichmuller p b)))
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_teichmuller V X.dist] at hsw
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_teichmuller_sub V X.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller_sub_lt_iff V X.dist] at hsw
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsCloseToTeichmuller
  constructor
  · rintro ⟨h, hlt⟩
    exact hsw.1 (by exact_mod_cast hlt)
  · intro h
    exact ⟨hx, by exact_mod_cast hsw.2 h⟩
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
