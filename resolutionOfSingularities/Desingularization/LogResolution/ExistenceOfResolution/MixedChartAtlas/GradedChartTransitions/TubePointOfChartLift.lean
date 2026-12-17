import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPoint
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPointInTube
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.UntiltPointOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TubePointOfChartLift
section
open NNReal
universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_isCenter (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) (q : Ideal c.A) (hq : q.IsPrime)
    (hqv : ∀ a : c.A, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD).seminorm (a : K) < 1 ↔ a ∈ q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q) := by
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  let P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q)
  have hA : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.chart_le_liftedPoint hk c j hD
  have hker : ∀ a : c.A, a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.centerIdeal Vp c j → a ∈ q := by
    intro a ha
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField Vp c j ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ = 0 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField_of, RingHom.mem_ker.1 ha, map_zero]
    have hnU : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localizedChart Vp c j) (a : K) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.localToUntiltField_eq_zero_iff Vp c j _).1 h0
    have hv0 : P.seminorm a = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_eq_zero_iff hC P (hA a a.2).1).2 hnU
    exact (hqv a).1 (by rw [hv0]; exact zero_lt_one)
  have hbU : ∀ b : c.A, b ∉ q → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q) (b : K) := fun b hb =>
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ hb⟩
  have hb1 : ∀ b : c.A, b ∉ q → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hqv b).1 h))
  have hRP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q ≤ P.R := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA x hx).1
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.centerIdeal Vp c j) (fun h => hb (hker b h))
  refine ⟨hRP, fun f hf => ?_⟩
  obtain ⟨a, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A q hq f hf
  have hfa : P.seminorm f = P.seminorm a := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P (hRP hf) (hA b b.2).1
    rw [e, hb1 b hb, mul_one] at this
    exact this.symm
  have haR : (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2
  have hUfa : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q) f ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q) (a : K) := by
    constructor
    · intro h; rw [← e]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mul h (hbU b hb)
    · intro h
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_mul_right (x := (b : K)) ?_ (hbU b hb).1 hf
      rw [mul_comm, e]; exact h
  refine ⟨hfa ▸ (hA a a.2).2, ?_⟩
  rw [hfa, hqv a, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_nonUnitsIn_localizationAt_iff c.A q hq a, hUfa]
  exact ⟨fun h => h.2, fun h => ⟨haR, h⟩⟩

end
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.existsTubePointOfChartLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsTubePointOfChartLift k := by
  intro M hM K K' _ _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hs c u _ R' hR' hNU j τ hL hD hres
  have hk : ∃ M : Submonoid ℤ, IsLocalization M k := ⟨M, hM⟩
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p))) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) _ hD).2.1
  obtain ⟨q, hq, rfl⟩ := hR'
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_mem_tube hk X'.F V hs.2.2.2 c j τ hL hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.isChartLift_liftedPoint hk c j hD τ hL,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_isCenter hk c j hD q hq ?_⟩
  intro a
  obtain ⟨s, hs'⟩ := c.surj a
  rw [← hs', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_seminorm hk c j hD s, NNReal.coe_lt_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.untiltNorm_lt_one_iff hD, hres, ← hNU,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_nonUnitsIn_localizationAt_iff c.A q hq]

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TubePointOfChartLift
