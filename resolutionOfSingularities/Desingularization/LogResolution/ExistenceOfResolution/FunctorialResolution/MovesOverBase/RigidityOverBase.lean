import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.DistinguishedUntiltNorm
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftBallPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.QuotientHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.SpecSeparation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.DominatingChartPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RigidityOverBase
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.naturalChart_powerSeriesFrame {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O) (τB : Fin D.baseChart.n → O) (ρ₀ : O)
    (ιB : D.baseChart.S →+* MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O))
    (h : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O))
    (κ : D.chart.S →+* MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) ⧸
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h})
    (hLB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) τB)
    (hπB : Vp.v (∏ i, τB i ^ D.baseChart.C.α i) = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i))
    (hρ₀ : Vp.v ρ₀ = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ^ Bs.N)
    (hFF : ιB (D.baseChart.C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)
    (hcc : ∀ x, MvPowerSeries.constantCoeff (ιB x) = j₁ (D.baseLift.L.Φ x))
    (ht : ∀ i, ιB (D.baseChart.C.coord i) = MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.coord i))) +
        MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.logCoordOrOne i)) * WittVector.teichmuller p ρ₀) *
          MvPowerSeries.X (Fin.castAdd 0 i))
    (hκFF : κ (D.chart.C.equation p) = 0) (hκΦ : ∀ x, κ (D.baseLift.L.Φ x) = Ideal.Quotient.mk _ (ιB x))
    (j₂ : D.chart.S →+* WittVector p O) (τ₂ : Fin D.chart.n → O) (hL₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C j₂ τ₂)
    (hD₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (D.chart.C.equation p)))
    (hSim : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear Vp D.baseChart.C Bs.N (j₁.comp D.baseLift.L.Φ) (j₂.comp D.baseLift.L.Φ) (fun a => j₁ (D.baseLift.v a))
      (fun a => j₂ (D.baseLift.v a)) (Vp.v (∏ i, τ₁ i ^ D.chart.C.α i))) :
    ∃ (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ∧
      ∀ x (g : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O)),
        Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h}) g = κ x →
        j₂ x - ψ g ∈ Ideal.span {j₂ (D.chart.C.equation p)} := by
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) D.chart.n D.chart.S D.chart.C j₂).1
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) D.baseChart.n D.baseChart.S D.baseChart.C (j₂.comp D.baseLift.L.Φ)).1
  obtain ⟨⟨τB₂, hLB₂, -⟩, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp D.baseChart.n D.baseChart.S D.chart.n D.chart.S D.baseChart.C D.chart.C D.baseLift.L j₂ τ₂ J' J hL₂ hJ' hJ
  have hDB₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp D.baseChart.n D.baseChart.S D.baseChart.C _ _ hLB
  have hDB₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp D.baseChart.n D.baseChart.S D.baseChart.C _ _ hLB₂
  have hρ : Vp.v ρ₀ = Vp.v (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N := by rw [hρ₀, hπB]
  have hSim' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear Vp D.baseChart.C Bs.N (j₁.comp D.baseLift.L.Φ) (j₂.comp D.baseLift.L.Φ) (fun a => j₁ (D.baseLift.v a))
      (fun a => j₂ (D.baseLift.v a)) (Vp.v (∏ i, τB i ^ D.baseChart.C.α i)) := by rw [hπB]; exact hSim
  obtain ⟨ε, ψ, hψ, hrad, hr1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.similarLiftIsBallPoint Vp D.baseChart.n 0 D.baseChart.S hAC D.baseChart.C Bs.N
    (j₁.comp D.baseLift.L.Φ) (j₂.comp D.baseLift.L.Φ) τB τB₂ (fun a => j₁ (D.baseLift.v a)) (fun a => j₂ (D.baseLift.v a)) ρ₀ ιB Bs.one_le_N
    hLB hLB₂ hDB₁ hDB₂ hρ hcc ht (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hSim'
  refine ⟨ε, ψ, hψ, by rw [← hπB]; exact hrad, ?_⟩
  have hsub : Ideal.span {(j₂.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)} ≤ Ideal.span {j₂ (D.chart.C.equation p)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨j₂ D.baseLift.L.v, by rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul, mul_comm]⟩
  have hζξ : ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h) ∈ Ideal.span {j₂ (D.chart.C.equation p)} := by
    have h1 := hsub (hr1 (D.baseChart.C.equation p))
    have h2 : (j₂.comp D.baseLift.L.Φ) (D.baseChart.C.equation p) ∈ Ideal.span {j₂ (D.chart.C.equation p)} :=
      hsub (Ideal.subset_span rfl)
    rw [hFF] at h1
    have h3 := Ideal.sub_mem _ h2 h1
    rwa [sub_sub_cancel] at h3
  have : IsDomain (WittVector p O ⧸ Ideal.span {j₂ (D.chart.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hD₂).2.1
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) ⧸
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h} →+* WittVector p O ⧸ Ideal.span {j₂ (D.chart.C.equation p)},
      ∀ g, ψ' (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (ψ g) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (ψ : _ →+* WittVector p O)) ?_, fun g => rfl⟩
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, RingHom.coe_coe, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hζξ, mul_zero]
  have hle : Ideal.span {D.chart.C.equation p} ≤ (Ideal.span {j₂ (D.chart.C.equation p)}).comap j₂ :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))
  let q₁ := Ideal.quotientMap (Ideal.span {j₂ (D.chart.C.equation p)}) j₂ hle
  let q₂ : D.chart.S ⧸ Ideal.span {D.chart.C.equation p} →+* WittVector p O ⧸ Ideal.span {j₂ (D.chart.C.equation p)} :=
    Ideal.Quotient.lift _ (ψ'.comp κ) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, map_mul, hκFF, mul_zero, map_zero])
  have hq₁ : ∀ x, q₁ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (j₂ x) := fun x => rfl
  have hq₂ : ∀ x, q₂ (Ideal.Quotient.mk _ x) = ψ' (κ x) := fun x => rfl
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  have hqf : q₁.comp f = q₂.comp f := by
    refine Ideal.Quotient.ringHom_ext ?_
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hf1]
    ext x
    simp only [RingHom.comp_apply]
    rw [hq₁, hq₂, hκΦ, hψ']
    exact Ideal.Quotient.eq.mpr (hsub (hr1 x))
  obtain ⟨U, hU, hUi⟩ := hO.2.2.1
  have hπ : X.π = Bs.X.π.comap ρ := hO.2.1
  have hst : D.chart.IsStrict X.π (Empty.elim : Empty → Set X.V) := ⟨D.chart_isStrict.2.2.2.2.1, fun n => n.elim⟩
  have := D.chart_isOpenImmersion
  have hq : q₁ = q₂ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.ringHom_eq_of_spec_comp_eq ρ U D.chart.c q₁ q₂ ?_ ?_
    · rw [← hf2, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hqf]
    · intro x
      have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.genericPoint_mem_offLocus Vp D.chart X.π Empty.elim hst j₂ ⟨⟨τ₂, hL₂⟩, hD₂⟩ x
      rw [hπ, Scheme.IdealSheafData.support_comap] at hoff
      have hU' : ∀ y, y ∈ (U : Set Bs.X.V) ↔ y ∉ (Bs.X.π.support : Set Bs.X.V) := by
        intro y; rw [hU]; rfl
      rw [← SetLike.mem_coe, hU']
      exact hoff
  intro x g hg
  have e1 := RingHom.congr_fun hq (Ideal.Quotient.mk _ x)
  rw [hq₁, hq₂, ← hg, hψ'] at e1
  exact Ideal.Quotient.eq.mp e1
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.rigidOverBase_of_existsPowerSeriesChartFrame (p : ℕ) [Fact p.Prime] (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsPowerSeriesChartFrame.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NaturalChartsRigidOverBase.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hSF hAC' j₁ j₂ τ₁ τ₂ hL₁ hL₂ hD₁ hD₂ hSim
  obtain ⟨τB, ρ₀, ιB, h, κ, hLB, hπB, hρ₀, hFF, hcc, ht, hκFF, hκc, hκt, hκΦ⟩ :=
    hW sB Bs s X ρ hO hMC hE D O Vp hAC hSF j₁ τ₁ hL₁ hD₁
  obtain ⟨ε, ψ, hψ, hrad, hrd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.naturalChart_powerSeriesFrame hO D Vp hAC j₁ τ₁ τB ρ₀ ιB h κ hLB hπB hρ₀ hFF hcc ht hκFF hκΦ j₂ τ₂ hL₂ hD₂ hSim
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.isNearOfWindowReading p O Vp D.chart.n D.chart.S D.chart.C j₁ j₂ τ₁ τ₂ (D.baseChart.n + 0) _ κ ε ψ hL₁ hL₂ hD₁ hD₂ hκc hκt hψ hrad hrd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.existsPowerSeriesChartFrame_of_existsWindowData (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsWindowData.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsPowerSeriesChartFrame.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hSF j₁ τ₁ hL hDi
  obtain ⟨W⟩ := hD sB Bs s X ρ hO hMC hE D O Vp hAC hSF j₁ τ₁ hL hDi
  obtain ⟨κ, hκFF, hκc, hκt, hκΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.exists_powerSeries_quotient_hom D Vp j₁ τ₁ W hL
  exact ⟨W.baseCoordinates, W.scale, W.powerSeriesMap, W.equationRemainder, κ, W.isLift_baseCoordinates, W.valuation_baseMonomial, W.valuation_scale, W.powerSeriesMap_equation, W.constantCoeff_powerSeriesMap, W.powerSeriesMap_coordinate, hκFF, hκc, hκt, hκΦ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.rigidOverBase_of_existsWindowData (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsWindowData.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NaturalChartsRigidOverBase.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.rigidOverBase_of_existsPowerSeriesChartFrame p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.existsPowerSeriesChartFrame_of_existsWindowData p hD)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RigidityOverBase
