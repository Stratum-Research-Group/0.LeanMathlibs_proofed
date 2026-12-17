import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isSamePoint_of_isImagePoint {V B : Scheme.{u}} {ρ : V ⟶ B} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O}
    {χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p} {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χ₁ j₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χ₂ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ := by
  obtain ⟨a, ea⟩ := h₁
  obtain ⟨b, eb⟩ := h₂
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff]
  refine ⟨a.symm.trans b, ?_⟩
  rw [← ea, ← eb, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isImagePoint_of_isSamePoint {V B : Scheme.{u}} {ρ : V ⟶ B} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O}
    {χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p} {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χ₁ j₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χ₂ j₂ := by
  obtain ⟨a, ea⟩ := h₁
  obtain ⟨b, eb⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff _ _ _ _).1 h₂
  refine ⟨a.trans b, ?_⟩
  rw [← eb, ← ea, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp a b, Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.spec_quotEquivOfEq_self {R : Type u} [CommRing R] {I : Ideal R} (h : I = I) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) = 𝟙 _ := by
  have hid : (Ideal.quotEquivOfEq h).toRingHom = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun s => by simp)
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.span_eq_of_isDistinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ η : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hη : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp η)
    (h : η ∈ Ideal.span {ξ}) : Ideal.span {η} = Ideal.span {ξ} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp ξ η c hξ hη (by rw [← hc, mul_comm])
  rw [← hc, Ideal.span_singleton_mul_left_unit hu]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.isMoveLift_unique_mod (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {nB : ℕ} {SB : Type u} [CommRing SB] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ)
    (j η η' : SB →+* WittVector p O) (β : Fin nB → O) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift Vp CB N j β η)
    (hm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift Vp CB N j β η') (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (η (CB.equation p))) :
    ∀ s, η' s - η s ∈ Ideal.span {η (CB.equation p)} := by
  have hEU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartMapEqOfCoordsEq Vp nB SB CB (η (CB.equation p)) ((Ideal.Quotient.mk _).comp η')
    ((Ideal.Quotient.mk _).comp η) hD ?_ ?_
  · intro s
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hEU s
  · intro i
    simp only [RingHom.comp_apply]
    rw [hm.2 i, hm'.2 i]
  · intro s
    simp only [RingHom.comp_apply]
    rw [← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltRingNorm_mk Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hD]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltNorm_lt_one_of_v_coeff_zero_lt_one Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hD _ ?_
    have e : η' s - η s = (η' s - j s) - (η s - j s) := by ring
    have e2 : (η' s - η s).coeff 0 = WittVector.constantCoeff (η' s - η s) := rfl
    rw [e2, e, map_sub]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hm'.1 s) (hm.1 s))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
