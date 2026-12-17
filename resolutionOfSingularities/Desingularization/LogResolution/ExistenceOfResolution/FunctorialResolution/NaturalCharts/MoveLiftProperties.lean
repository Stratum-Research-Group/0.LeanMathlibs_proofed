import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.SimilarityReduction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction {V B : Scheme.{u}} (ρ : V ⟶ B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p) (Φ : χB.S →+* χ.S)
    (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hf : f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ)
    (hc : Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ) (j : χ.S →+* WittVector p O) (jB : χB.S →+* WittVector p O)
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {jB (χB.C.equation p)})
    (hj : ∀ sB, j (Φ sB) - jB sB ∈ Ideal.span {jB (χB.C.equation p)}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB := by
  refine ⟨h, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [Category.assoc, ← hc]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  have hfs : f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Φ x) := RingHom.congr_fun hf x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hfs, Ideal.quotientMap_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
  rw [Ideal.Quotient.eq]
  exact hj x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isMoveLift_properties (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {nB : ℕ} {SB : Type u} [CommRing SB] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (hN : 1 ≤ N)
    (j η : SB →+* WittVector p O) (τ β : Fin nB → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β η) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB η τ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (η (CB.equation p)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j η = V.v (∏ i, τ i ^ CB.α i) ^ N * Finset.univ.sup (fun i => V.v (β i)) := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  have ht := hm.2
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB η τ := by
    refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [ht i, hW]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB η τ hlift
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hν : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (η (CB.equation p)) (j (CB.logCoordOrOne i)) ≠ 0 := by
    intro i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hj.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [V.eq_zero _ h0]
      exact zero_pow (by have := CB.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  refine ⟨hlift, hD, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i]
  simp only [add_sub_cancel_left]
  rw [hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one, mul_assoc, mul_div_cancel_left₀ _ (hν i),
    map_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
