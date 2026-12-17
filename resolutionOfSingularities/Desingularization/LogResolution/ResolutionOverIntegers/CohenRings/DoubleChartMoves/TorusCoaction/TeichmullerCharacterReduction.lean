import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.reductionEq_trans {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' j'' : S →+* WittVector p O} {ϖ : O}
    (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j j' ϖ) (h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j' j'' ϖ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j j'' ϖ := by
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · have hs := Ideal.add_mem _ (h1.1 s) (h2.1 s)
    rwa [sub_add_sub_cancel'] at hs
  · obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (h1.2 i hi)
    have hle : Ideal.span {ϖ * WittVector.constantCoeff (j' (C.coord i))} ≤
        Ideal.span {ϖ * WittVector.constantCoeff (j (C.coord i))} := by
      rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨1 + ϖ * x, ?_⟩
      have hc : WittVector.constantCoeff (j' (C.coord i)) =
          WittVector.constantCoeff (j (C.coord i)) + x * (ϖ * WittVector.constantCoeff (j (C.coord i))) := by
        rw [hx]; ring
      rw [hc]; ring
    have hs := Ideal.add_mem _ (h1.2 i hi) (hle (h2.2 i hi))
    rwa [sub_add_sub_cancel'] at hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.reductionEq_symm (Vp : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {ϖ : O} (hϖ : Vp.v ϖ < 1) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j j' ϖ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j' j ϖ := by
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · rw [← neg_sub]; exact neg_mem (h.1 s)
  · obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (h.2 i hi)
    set a := WittVector.constantCoeff (j (C.coord i))
    set a' := WittVector.constantCoeff (j' (C.coord i))
    have hx' : a' = a * (1 + ϖ * x) := by
      have hc : a' = a + x * (ϖ * a) := by rw [hx]; ring
      rw [hc]; ring
    have hlt : Vp.v (ϖ * x) < 1 := by
      rw [map_mul]
      calc Vp.v ϖ * Vp.v x ≤ Vp.v ϖ * 1 := by gcongr; exact Vp.le_one x
        _ = Vp.v ϖ := mul_one _
        _ < 1 := hϖ
    have hv1 : Vp.v (1 + ϖ * x) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])]; exact map_one _
    obtain ⟨w, hw⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionBallValuation.isUnit_of_v_eq_one Vp hv1).exists_left_inv
    refine Ideal.mem_span_singleton'.mpr ⟨-(x * w), ?_⟩
    calc -(x * w) * (ϖ * a') = -(x * ϖ * a) * (w * (1 + ϖ * x)) := by rw [hx']; ring
      _ = a - a' := by rw [hw, hx']; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.reductionEq_comp_ringEquiv_iff {n₁ n₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂)
    (e : S₂ ≃+* S₁) (hn : n₂ = n₁) (ht : ∀ i, e (C₂.coord i) = C₁.coord (Fin.cast hn i))
    (hxs : ∀ i, i ∈ C₂.xs ↔ Fin.cast hn i ∈ C₁.xs) {j j' : S₁ →+* WittVector p O} {ϖ : O} :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C₂ (j.comp e.toRingHom) (j'.comp e.toRingHom) ϖ ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C₁ j j' ϖ := by
  subst hn
  simp only [Fin.cast_eq_self] at ht hxs
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ht]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s => ?_, fun i hi => h2 i ((hxs i).mpr hi)⟩
    simpa using h1 (e.symm s)
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => h1 (e s), fun i hi => h2 i ((hxs i).mp hi)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.teichmullerCharacter_eq {l : ℕ} (c : Fin l → Oˣ) (u : Fin l → ℤ) :
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.teichmullerCharacter p c u : WittVector p O) = WittVector.teichmuller p ((∏ k, c k ^ u k : Oˣ) : O) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.teichmullerCharacter, ← Units.coe_map, map_prod]
  simp only [map_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.teichmuller_mul_teichmullerCharacter_inv {l : ℕ} (c : Fin l → Oˣ) (u : Fin l → ℤ) :
    WittVector.teichmuller p ((∏ k, c k ^ u k : Oˣ) : O) * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.teichmullerCharacter p (fun k => (c k)⁻¹) u : WittVector p O) = 1 := by
  rw [teichmullerCharacter_eq, ← map_mul, ← Units.val_mul, ← Finset.prod_mul_distrib]
  simp only [inv_zpow', ← zpow_add, add_neg_cancel, zpow_zero, Finset.prod_const_one, Units.val_one,
    map_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
