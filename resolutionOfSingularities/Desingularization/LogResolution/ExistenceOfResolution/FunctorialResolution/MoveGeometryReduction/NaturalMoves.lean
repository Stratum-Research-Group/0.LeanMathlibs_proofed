import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalMoves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalImagesAreMoves (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImagesAreMoves.{u} p := by
  intro sB Bs s X ρ _ _ _ D O _ _ _ Vp _ _ j β J j' hj hβ hJ _ hm hj' himg
  obtain ⟨⟨τ₀, hl⟩, hd⟩ := hj
  obtain ⟨τB, hlB, hvB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom Vp D.baseChart.C D.chart.C D.baseLift.L j τ₀ hl
  obtain ⟨hlB', hdB', hdV⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isMoveLift_properties Vp D.baseChart.C Bs.N Bs.one_le_N (j.comp D.baseLift.L.Φ) (J.comp D.deformation.ψ) τB β hlB hm
  obtain ⟨f, hf, hc⟩ := D.exists_reduction_comm
  obtain ⟨v₀, hv₀, hψFF⟩ := D.deformation.baseEquation_eq_unit_mul
  have h1 : Ideal.span {j (D.chart.C.equation p)} = Ideal.span {(j.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)} := by
    rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (D.baseLift.L.v_unit.map j)]
  have hJψ : Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} = Ideal.span {J D.deformation.FFn} := by
    rw [RingHom.comp_apply, hψFF, map_mul, Ideal.span_singleton_mul_left_unit (hv₀.map J)]
  have h2 : Ideal.span {j' (D.chart.C.equation p)} = Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} := by
    rw [hJψ]; exact himg.1.symm
  have hj2 : ∀ sB, j' (D.baseLift.L.Φ sB) - (J.comp D.deformation.ψ) sB ∈ Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} := by
    intro sB
    obtain ⟨φ, hφ1, hφ2⟩ := himg.2
    have e := hφ2 (D.baseLift.L.Φ sB)
    rw [D.deformation.htΦ sB, hφ1] at e
    rw [hJψ, RingHom.comp_apply, ← Ideal.Quotient.eq]
    exact e.symm
  refine ⟨D.baseChart, D.baseColors, D.baseExponents, j.comp D.baseLift.L.Φ, J.comp D.deformation.ψ, D.baseChart_isStrict, D.baseChart_isOpenImmersion,
    ⟨⟨τB, hlB⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.baseChart.C _ τB hlB⟩, ⟨⟨τB, hlB'⟩, hdB'⟩,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc j _ h1 (fun sB => by simp),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc j' _ h2 hj2, hm.1, ?_⟩
  rw [hdV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp D.chart_isStrict j, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd D.chart.C hl, ← hvB]
  have hsup : Finset.univ.sup (fun i => Vp.v (β i)) < 1 := by
    rw [Finset.sup_lt_iff (by simp)]
    exact fun i _ => hβ i
  have hpos : 0 < Vp.v (∏ i, τB i ^ D.baseChart.C.α i) :=
    pos_iff_ne_zero.2 (fun h0 => hlB.2.1 (Vp.eq_zero _ h0))
  have key : Vp.v (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N * Finset.univ.sup (fun i => Vp.v (β i)) <
      Vp.v (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N := mul_lt_of_lt_one_right (pow_pos hpos _) hsup
  exact_mod_cast key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.movesAreNatural (p : ℕ) [Fact p.Prime] (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesAreNatural.{u} p := by
  intro sB Bs s X ρ hOv _ _ D O _ _ _ Vp hAC hSF j jQ hj hjQ hM
  obtain ⟨χB', LB', γB', jB, jB', hstB', -, hjB, hjB', hIj, hIQ, hscB, hdB⟩ := hM
  obtain ⟨⟨τ₀, hl⟩, hd⟩ := hj
  obtain ⟨τB, hlB, hvB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom Vp D.baseChart.C D.chart.C D.baseLift.L j τ₀ hl
  obtain ⟨f, hf, hc⟩ := D.exists_reduction_comm
  have h1 : Ideal.span {j (D.chart.C.equation p)} = Ideal.span {(j.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)} := by
    rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (D.baseLift.L.v_unit.map j)]
  have hIjΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ D.chart j D.baseChart (j.comp D.baseLift.L.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc j _ h1 (fun sB => by simp)
  have hjΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.baseChart (j.comp D.baseLift.L.Φ) :=
    ⟨⟨τB, hlB⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.baseChart.C _ τB hlB⟩
  have hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp D.chart j X.π = (Vp.v (∏ i, τB i ^ D.baseChart.C.α i) : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp D.chart_isStrict j, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd D.chart.C hl, ← hvB]
  rw [hpi] at hdB
  have hpowle : Vp.v (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N ≤ 1 := pow_le_one₀ zero_le hlB.2.2.le
  have hdB1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB'.C jB jB' : ℝ) < 1 := lt_of_lt_of_le hdB (by exact_mod_cast hpowle)
  obtain ⟨j₂, hj₂, hS₂, hsc₂, hd₂⟩ := hBT sB Bs.X O Vp hAC hSF χB' LB' γB' hstB' D.baseChart D.baseColors D.baseExponents D.baseChart_isStrict
    jB jB' (j.comp D.baseLift.L.Φ) hjB hjB' hjΦ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isSamePoint_of_isImagePoint hIj hIjΦ) hscB hdB1
  obtain ⟨⟨τ₂, hl₂⟩, hD₂⟩ := hj₂
  have hd₂' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C (j.comp D.baseLift.L.Φ) j₂ < Vp.v (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N := by
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C (j.comp D.baseLift.L.Φ) j₂ : ℝ) < (Vp.v (∏ i, τB i ^ D.baseChart.C.α i) : ℝ) ^ Bs.N :=
      lt_of_le_of_lt (by exact_mod_cast hd₂) hdB
    exact_mod_cast this
  obtain ⟨β, hβ, j'', hmv, hj''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.exists_moveLift_of_ball Vp _ _ hAC D.baseChart.C Bs.N (j.comp D.baseLift.L.Φ) j₂ τB τ₂
    Bs.one_le_N hlB hl₂ hsc₂ hd₂'
  refine ⟨β, hβ, fun J _ _ hm j' hj' himg => ?_⟩
  obtain ⟨-, hDJψ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isMoveLift_properties Vp D.baseChart.C Bs.N Bs.one_le_N (j.comp D.baseLift.L.Φ) (J.comp D.deformation.ψ) τB β
    hlB hm
  obtain ⟨-, hD'', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isMoveLift_properties Vp D.baseChart.C Bs.N Bs.one_le_N (j.comp D.baseLift.L.Φ) j'' τB β hlB hmv
  have hEU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isMoveLift_unique_mod Vp D.baseChart.C Bs.N (j.comp D.baseLift.L.Φ) (J.comp D.deformation.ψ) j'' β hm hmv hDJψ
  have hs1 : Ideal.span {j'' (D.baseChart.C.equation p)} = Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.span_eq_of_isDistinguished Vp hDJψ hD'' ?_
    have h := (Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)}).add_mem (hEU (D.baseChart.C.equation p))
      (Ideal.subset_span (Set.mem_singleton _))
    rwa [sub_add_cancel] at h
  have hs2 : Ideal.span {j'' (D.baseChart.C.equation p)} = Ideal.span {j₂ (D.baseChart.C.equation p)} := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.span_eq_of_isDistinguished Vp hD₂ hD'' ?_
    have h := (Ideal.span {j₂ (D.baseChart.C.equation p)}).add_mem (hj'' (D.baseChart.C.equation p)) (Ideal.subset_span (Set.mem_singleton _))
    rwa [sub_add_cancel] at h
  have hξ : Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} = Ideal.span {j₂ (D.baseChart.C.equation p)} := hs1.symm.trans hs2
  obtain ⟨v₀, hv₀, hψFF⟩ := D.deformation.baseEquation_eq_unit_mul
  have hJψ : Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} = Ideal.span {J D.deformation.FFn} := by
    rw [RingHom.comp_apply, hψFF, map_mul, Ideal.span_singleton_mul_left_unit (hv₀.map J)]
  have h2 : Ideal.span {j' (D.chart.C.equation p)} = Ideal.span {j₂ (D.baseChart.C.equation p)} :=
    himg.1.symm.trans (hJψ.symm.trans hξ)
  have hj2 : ∀ sB, j' (D.baseLift.L.Φ sB) - j₂ sB ∈ Ideal.span {j₂ (D.baseChart.C.equation p)} := by
    intro sB
    have hA : j' (D.baseLift.L.Φ sB) - (J.comp D.deformation.ψ) sB ∈ Ideal.span {(J.comp D.deformation.ψ) (D.baseChart.C.equation p)} := by
      obtain ⟨φ, hφ1, hφ2⟩ := himg.2
      have e := hφ2 (D.baseLift.L.Φ sB)
      rw [D.deformation.htΦ sB, hφ1] at e
      rw [hJψ, RingHom.comp_apply, ← Ideal.Quotient.eq]
      exact e.symm
    rw [hξ] at hA
    have hB := hEU sB
    rw [hξ] at hB
    have e : j' (D.baseLift.L.Φ sB) - j₂ sB =
        (j' (D.baseLift.L.Φ sB) - (J.comp D.deformation.ψ) sB) - (j'' sB - (J.comp D.deformation.ψ) sB) + (j'' sB - j₂ sB) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ hA hB) (hj'' sB)
  have hI' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ D.chart j' D.baseChart j₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc j' j₂ h2 hj2
  have hIQ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ D.chart jQ D.baseChart j₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isImagePoint_of_isSamePoint hIQ hS₂
  obtain ⟨a, ea⟩ := hIQ2
  obtain ⟨b, eb⟩ := hI'
  have hab : Ideal.span {jQ (D.chart.C.equation p)} = Ideal.span {j' (D.chart.C.equation p)} := a.trans b.symm
  have hsep : IsSeparated ρ := by
    have : IsSeparated (ρ ≫ Bs.X.str) := hOv.1 ▸ X.crs.1
    exact IsSeparated.of_comp ρ Bs.X.str
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff _ _ _ _).2 ⟨hab, ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltPointsUnique p sB s Bs.X X ρ hsep hOv.2.1 hOv.2.2.1 O Vp hAC hSF D.chart D.colors D.exponents D.chart_isStrict j' hj' _ ?_
  calc (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hab).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint D.chart jQ) ≫ ρ
      = Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq b.symm).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq a).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint D.chart jQ ≫ ρ := by
        rw [← Category.assoc (Spec.map _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp a b.symm, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq b.symm).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq b).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint D.chart j' ≫ ρ := by
        rw [ea, eb]
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint D.chart j' ≫ ρ := by
        rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp b b.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.spec_quotEquivOfEq_self, Category.id_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalMoves
