import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.ExtensionAlongCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.hasSameCenter_ball_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} {S : Type u} [CommRing S] (je : S →+* WittVector p O)
    (ι : S →+* MvPowerSeries (Fin m) (WittVector p O))
    (hc0 : ∀ s, MvPowerSeries.constantCoeff (ι s) = je s) {ε : Fin m → O}
    (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp je (ψ.toRingHom.comp ι) := by
  intro s
  obtain ⟨c, hc, hci⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius Vp ε
  have hc1 : Vp.v c < 1 := hc ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one Vp hψ.1
  set f : MvPowerSeries (Fin m) (WittVector p O) :=
    ι s - MvPowerSeries.C (MvPowerSeries.constantCoeff (ι s)) with hf
  have hf0 : MvPowerSeries.constantCoeff f = 0 := by simp [hf]
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint Vp f hf0 ε ψ hψ c hci
  have heq : (ψ.toRingHom.comp ι) s - je s = ψ f := by
    rw [hf, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hc0 s]; rfl
  rw [heq]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  rw [← hx, map_mul]
  have h1 : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
    simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]
  rw [h1, map_mul]
  calc Vp.v (WittVector.constantCoeff x) * Vp.v c ≤ 1 * Vp.v c :=
        mul_le_mul_of_nonneg_right (Vp.le_one _) zero_le
    _ = Vp.v c := one_mul _
    _ < 1 := hc1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.ball_point_lift_properties (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {nB : ℕ} {SB : Type u} [CommRing SB] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB)
    (jB : SB →+* WittVector p O) (τB : Fin nB → O) (hjB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB jB τB) (ρ₀ : O)
    (ι : SB →+* MvPowerSeries (Fin (nB + 0)) (WittVector p O))
    (hι : ∀ i, ι (CB.coord i) = MvPowerSeries.C (jB (CB.coord i)) +
      MvPowerSeries.C (jB (CB.logCoordOrOne i) * WittVector.teichmuller p ρ₀) * MvPowerSeries.X (Fin.castAdd 0 i))
    (ε : Fin (nB + 0) → O)
    (ψ : MvPowerSeries (Fin (nB + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB (ψ.toRingHom.comp ι) τB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((ψ.toRingHom.comp ι) (CB.equation p)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp CB jB (ψ.toRingHom.comp ι) = Vp.v ρ₀ * Finset.univ.sup (fun i => Vp.v (ε (Fin.castAdd 0 i))) := by
  have ht : ∀ i, (ψ.toRingHom.comp ι) (CB.coord i) = jB (CB.coord i) + jB (CB.logCoordOrOne i) * WittVector.teichmuller p ρ₀ *
      WittVector.teichmuller p (ε (Fin.castAdd 0 i)) := by
    intro i
    show ψ (ι (CB.coord i)) = _
    rw [hι i, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2]
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB (ψ.toRingHom.comp ι) τB := by
    refine ⟨fun i hi => ?_, hjB.2.1, hjB.2.2⟩
    obtain ⟨w, hw, he⟩ := hjB.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p (ε (Fin.castAdd 0 i)) * WittVector.teichmuller p ρ₀),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul Vp _ (hψ.1 _) _), ?_⟩
    rw [ht i]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp nB SB CB _ τB hlift
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  have hν : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((ψ.toRingHom.comp ι) (CB.equation p)) (jB (CB.logCoordOrOne i)) ≠ 0 := by
    intro i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hjB.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hjB.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Vp.eq_zero _ h0]
      exact zero_pow (by have := CB.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  refine ⟨hlift, hD, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i]
  simp only [add_sub_cancel_left]
  rw [hmul, hmul, hTm, hTm, mul_assoc, mul_div_cancel_left₀ _ (hν i)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.sub_mem_span_of_image_point {V B : Scheme.{u}} (ρ : V ⟶ B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p)
    [IsOpenImmersion χB.c]
    (Φ : χB.S →+* χ.S) (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hf : f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ)
    (hc : Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ) (j : χ.S →+* WittVector p O)
    (jB : χB.S →+* WittVector p O)
    (himg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) (sB : χB.S) : j (Φ sB) - jB sB ∈ Ideal.span {j (χ.C.equation p)} := by
  obtain ⟨h, e⟩ := himg
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint at e
  simp only [Category.assoc] at e
  rw [← hc] at e
  simp only [← Category.assoc] at e
  have e1 := (cancel_mono χB.c).1 e
  simp only [← Spec.map_comp] at e1
  have e2 := congrArg (fun g => g.hom (Ideal.Quotient.mk _ sB)) (Spec.map_injective e1)
  have hfs : f (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (Φ sB) := RingHom.congr_fun hf sB
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hfs, Ideal.quotientMap_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk] at e2
  rw [h, ← Ideal.Quotient.eq]
  exact e2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
