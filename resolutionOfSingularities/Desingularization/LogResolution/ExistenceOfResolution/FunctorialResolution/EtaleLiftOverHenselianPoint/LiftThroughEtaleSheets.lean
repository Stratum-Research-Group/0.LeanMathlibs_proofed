import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.StandardEtaleSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.LiftThroughEtaleSheets
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.maximalIdeal_isMaximal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp).IsMaximal := by
  refine ⟨⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.instIsPrimeValLtOneIdeal Vp).ne_top, fun J hJ => ?_⟩⟩
  obtain ⟨x, hxJ, hxm⟩ := SetLike.exists_of_lt hJ
  have h1 : Vp.v x = 1 := le_antisymm (Vp.le_one x) (not_lt.1 hxm)
  exact Ideal.eq_top_of_isUnit_mem J hxJ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one Vp x).2 h1)

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.instFieldQuotientMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Field (O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp) :=
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.maximalIdeal_isMaximal Vp
  Ideal.Quotient.field _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    (WittVector p O ⧸ Ideal.span {ξ}) →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp) (fun _ hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span Vp hξ hx)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp :=
  Ideal.Quotient.lift _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp).comp j) (fun x hx => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [RingHom.comp_apply, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span Vp hd (Ideal.subset_span rfl), mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ j hd :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.isUnit_of_residue_ne_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp ξ hξ a ≠ 0 → IsUnit a := by
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero Vp ha).map _

end

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.lift_through_etale_sheets : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsCenterTransport.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ χ₂ hs₁ hs₂ j₁ j₁' j₂ hc₁ hc₁' hc₂ hP hC
  have hd₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (χ₁.C.equation p)) := hc₁.2
  have hd₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁' (χ₁.C.equation p)) := hc₁'.2
  have hd₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (χ₂.C.equation p)) := hc₂.2
  have := χ₂.et
  have key : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₂ j₂ hd₂)) ≫ χ₂.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₁ j₁ hd₁)) ≫ χ₁.c := by
    obtain ⟨hs, hE⟩ := hP
    have hE' : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hs).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁)) ≫ χ₁.c =
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := hE
    have e5 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd₂).comp (Ideal.quotEquivOfEq hs).toRingHom).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₁ j₁ hd₁ :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
    calc Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₂ j₂ hd₂)) ≫ χ₂.c
        = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd₂)) ≫
            Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := by
          rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom_comp Vp χ₂ j₂ hd₂, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = _ := by
          rw [← hE', ← e5]
          simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have e6 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd₁').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₁ j₁ hd₁ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom_comp]
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_)
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff Vp j₁ j₁').1 hC t).symm
  have h : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₂ j₂ hd₂)) ≫ χ₂.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd₁')) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁' := by
    rw [key, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e6]
  obtain ⟨η, hη, hηr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.exists_etale_lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.residueHom Vp _ hd₁') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.isUnit_of_residue_ne_zero Vp _ hd₁')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltRingMonicHasRoot Vp hAC _ hd₁') χ₂.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.chartResidueHom Vp χ₂ j₂ hd₂) h
  obtain ⟨j₀, hj₀, hj₀ξ, hj₀η⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale Vp hAC hSF X.π χ₁ hs₁ j₁' hc₁' χ₂ hs₂ η hη
  refine ⟨j₀, hj₀, ⟨hj₀ξ.symm, ?_⟩, ?_⟩
  · have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₀ = (Ideal.quotEquivOfEq hj₀ξ.symm).toRingHom.comp η := by
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_)
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, ← hj₀η t, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
    show _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₀
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq χ₂ j₀, hq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hη]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff]
    intro t
    have h1 := congrArg (fun g => g (Ideal.Quotient.mk _ t)) hηr
    simp only [RingHom.comp_apply, ← hj₀η t] at h1
    exact h1.symm

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.lift_through_etale_sheets {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsCenterTransport.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.lift_through_etale_sheets

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.LiftThroughEtaleSheets
