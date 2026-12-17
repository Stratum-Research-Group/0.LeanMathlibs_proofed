import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.UntiltPointOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPoint
section
open NNReal
universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_nonUnitsIn_localizationAt_iff (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime) (a : A) :
    (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) ↔ a ∈ q := by
  constructor
  · rintro ⟨-, hU⟩
    by_contra ha
    exact hU ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha⟩
  · intro ha
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2, ?_⟩
    rintro ⟨-, ha0, hai⟩
    obtain ⟨x, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q hq _ hai
    apply hb
    have e2 : (b : K) = (a : K) * (x : K) := by
      rw [← e, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have e3 : b = a * x := Subtype.ext (by rw [e2]; rfl)
    rw [e3]
    exact Ideal.mul_mem_right _ _ ha

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_liftedPoint_of_mem_chart (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) {a : K} (ha : a ∈ c.A) :
    a ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD).R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_seminorm (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) (s : c.S) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD).seminorm ((c.σ s : c.A) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (c.C.equation p)) (j s) := by
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨hN1, -, -, -, -, hN6, -⟩ := hC _ hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_liftedPoint_of_mem_chart hk c j hD (c.σ s).2)]
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField Vp c j ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (c.σ s).2⟩) : ℝ) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.chartToUntiltRing_section, hN6, hN1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.chart_le_liftedPoint (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) :
    ∀ a ∈ c.A, a ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD).R ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD).seminorm a ≤ 1 := by
  intro a ha
  obtain ⟨s, hs⟩ := c.surj ⟨a, ha⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_liftedPoint_of_mem_chart hk c j hD ha, ?_⟩
  have e : a = ((c.σ s : c.A) : K) := by rw [hs]
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_seminorm hk c j hD s]
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.isChartLift_liftedPoint (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) (τ : Fin c.n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp c.C j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD) j τ := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.chart_le_liftedPoint hk c j hD, hL, fun s => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_liftedPoint_of_mem_chart hk c j hD (c.σ s).2, ?_⟩⟩
  show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField Vp c j ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (c.σ s).2⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.chartToUntiltRing_section]
  rfl

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPoint
