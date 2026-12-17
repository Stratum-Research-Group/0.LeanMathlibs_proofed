import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartSeminormUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.mem_ball_iff_of_chartDistance_le (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {a b : S →+* WittVector p O}
    {τa τb : Fin n → O} (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C a τa) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C b τb)
    (hda : IsDistinguished V (a (C.definingEquation p))) (hdb : IsDistinguished V (b (C.definingEquation p))) (hab : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C a b) {r : ℝ≥0}
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a b ≤ r) (hr : r < 1) {c : S →+* WittVector p O} {τc : Fin n → O}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C c τc)
    (hdc : IsDistinguished V (c (C.definingEquation p))) :
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C b c ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C b c ≤ r) ↔ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C a c ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a c ≤ r) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨CorrespondenceDistanceOfSameCenter.isNear_trans V hdb hdc hab h1, ?_⟩
    exact (CorrespondenceDistanceOfSameCenter.chartDistance_le_max V hU hAC ha hb hc hda hdb hab h1 (hd.trans_lt hr)
      (h2.trans_lt hr)).trans (max_le hd h2)
  · rintro ⟨h1, h2⟩
    have hba := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hda hdb hab
    have hs := CorrespondenceDistanceOfSameCenter.chartDistance_comm V hU hAC ha hb hab (hd.trans_lt hr)
    refine ⟨CorrespondenceDistanceOfSameCenter.isNear_trans V hda hdc hba h1, ?_⟩
    exact (CorrespondenceDistanceOfSameCenter.chartDistance_le_max V hU hAC hb ha hc hdb hda hba h1
      (hs.trans_lt (hd.trans_lt hr)) (h2.trans_lt hr)).trans (max_le (hs.trans_le hd) h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_refl (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j :=
  ⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => by rw [RingHom.comp_apply, sub_self]; exact Ideal.zero_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.chartDistance_self (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    (hd : IsDistinguished V (j (C.definingEquation p))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  simp only [sub_self, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.untiltNorm_zero V hN hd, zero_div]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
