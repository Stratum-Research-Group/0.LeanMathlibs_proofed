import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.ChartLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.NaturalPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.BallIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.NaturalChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.ChartIsometry
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.InverseChartIsomorphisms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_of_same_source_point {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {sB s : ℕ}
    {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    {χ χ₂ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {j : χ.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} {j' : χ'.S →+* WittVector p O}
    (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ' j') (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ₂ j j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ₂ j₂ χ' j' := by
  obtain ⟨χB, LB, γB, jB, jB', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  have h5' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isImagePoint_of_isSamePoint ρ hs h5
  have hπ : X.π = Bs.X.π.comap ρ := hO.2.1
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π := by
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ₂ j₂ χB jB h5', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ j χB jB h5]
  exact ⟨χB, LB, γB, jB, jB', h1, h2, h3, h4, h5', h6, h7, by rw [e]; exact h8⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.untiltNorm_radius_eq_of_same_point {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {sB s : ℕ}
    {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    {χ χ₂ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ)
    {L₂ : Fin s → Finset (Fin χ₂.n)} {γ₂ : Fin χ₂.n → ℕ} (hχ₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    {j : χ.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} {j' : χ'.S →+* WittVector p O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ' j') (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ₂ j j₂) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (∏ l, χ₂.C.coord l ^ γ₂ l)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) := by
  obtain ⟨χB, LB, γB, jB, jB', -, -, -, -, h5, -⟩ := hm
  have h5' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isImagePoint_of_isSamePoint ρ hs h5
  have hπ : X.π = Bs.X.π.comap ρ := hO.2.1
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π := by
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ₂ j₂ χB jB h5', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ j χB jB h5]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp hχ hj.2
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp hχ₂ hj₂.2
  have hr0 : X.r0 ≠ 0 := by have := X.r0_ge; omega
  have e' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (∏ l, χ₂.C.coord l ^ γ₂ l)) ^ X.r0 =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) ^ X.r0 :=
    NNReal.coe_injective (h2.trans (e.trans h1.symm))
  exact (pow_left_inj₀ (zero_le (α := ℝ≥0)) (zero_le (α := ℝ≥0)) hr0).1 e'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.one_iso_of_inverse_chart_and_natural_iso (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsNaturalChartWithInvolution.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NaturalChartMovesTransferToBalls.{u} p)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StrictChartMovesTransferToBalls.{u} p := by
  intro sB Bs s X ρ hO hMC hE O _ _ _ Vp hAC hF χ L γ hχ j jQ hj hjQ hm jQ₁ hjQ₁ hc hd
  obtain ⟨w, hw, hwQ, -⟩ := hE O Vp hAC hF χ L γ hχ χ L γ hχ j jQ hj hjQ hm
  obtain ⟨D, hwD, hinv⟩ := hN sB Bs s X ρ hO hMC hE w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.centre_mem_support Vp hχ hj hw)
  obtain ⟨jD, hjD, hsD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.chart_lift_at_point X O Vp hAC hF χ L γ hχ D.chart D.colors D.exponents D.chart_isStrict j hj w hw hwD
  obtain ⟨jQD, hjQD, hsQD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.chart_lift_at_point X O Vp hAC hF χ L γ hχ D.chart D.colors D.exponents D.chart_isStrict jQ hjQ w hwQ hwD
  have hmD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart jD D.chart jQD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_of_same_source_point Vp hO hm hsD) hsQD
  obtain ⟨τ₀, hl⟩ := hj.1
  have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp hχ hl hj.2
  have hr1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) < 1 := by rw [hr.1]; exact hr.2
  have hrD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.untiltNorm_radius_eq_of_same_point Vp hO hχ D.chart_isStrict hj hjD hm hsD
  have hlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C jQ jQ₁ : ℝ) < 1 := by exact_mod_cast lt_of_le_of_lt hd hr1
  obtain ⟨jQ₁D, hjQ₁D, hs₁D, hcQD, hdQD⟩ :=
    hB s X O Vp hAC hF χ L γ hχ D.chart D.colors D.exponents D.chart_isStrict jQ jQ₁ jQD hjQ hjQ₁ hjQD hsQD hc hlt
  obtain ⟨j₁D, hj₁D, hc₁D, hd₁D, hm₁D⟩ := hC sB Bs s X ρ hO hMC hE D hinv O Vp hAC hF jD jQD hjD hjQD hmD jQ₁D hjQ₁D hcQD
    (by rw [hrD]; exact hdQD.trans hd)
  have hlt' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.chart.C jD j₁D : ℝ) < 1 := by
    have h := lt_of_le_of_lt hd₁D (by rw [hrD]; exact hr1)
    exact_mod_cast h
  obtain ⟨j₁, hj₁, hs₁, hc₁, hd₁⟩ := hB s X O Vp hAC hF D.chart D.colors D.exponents D.chart_isStrict χ L γ hχ jD j₁D j hjD hj₁D hj
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ D.chart j jD hsD) hc₁D hlt'
  refine ⟨j₁, hj₁, hc₁, hd₁.trans (hrD ▸ hd₁D), ?_⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_of_same_source_point Vp hO hm₁D hs₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ D.chart jQ₁ jQ₁D hs₁D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.natural_iso_of_natural_move (p : ℕ) [Fact p.Prime] (hMN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesAreNatural.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NaturalChartMovesTransferToBalls.{u} p := by
  intro sB Bs s X ρ hO hMC hE D hinv O _ _ _ Vp hAC hF j jQ hj hjQ hm jQ₁ hjQ₁ hc hd
  have hN := Bs.one_le_N
  have := D.chart_isOpenImmersion
  obtain ⟨β, hβ, hMNβ⟩ := hMN sB Bs s X ρ hO hMC hE D O Vp hAC hF j jQ hj hjQ hm
  obtain ⟨⟨τP, hLP⟩, hdP⟩ := hj
  obtain ⟨⟨τQ, hLQ⟩, hdQ⟩ := hjQ
  obtain ⟨⟨τ₁, hL₁⟩, hd₁⟩ := hjQ₁
  obtain ⟨J, hJι, hJb, hJd, hJψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation hAC hN j τP β hLP hdP
    (fun b => (hβ b).le)
  obtain ⟨ρP, hRP, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isReduction Vp D.chart.C (r' := 0) (fun _ => 1) hLP (fun _ _ => rfl) (fun e => e.elim0)
    (fun _ => 0)
  obtain ⟨ρBP, hOP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isBasicOpenPointOver Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) ρP β hβ
  obtain ⟨jQ₀, τQ₀, ⟨hLQ₀, -, hAQ₀, hRQ₀⟩, hspan, φ, hφ1, hφ2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.natural_chart_points Vp hAC D.chart.C D.baseChart.C D.baseLift Bs.N D.deformation
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isTauOfNaturalChart_toLocalTranslation D.deformation 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesTorsorCoords_toLocalTranslation D.deformation 0 hN)
    j τP τP (fun _ => 1) β ρP ρBP hLP (fun _ _ => rfl) (fun b => (hβ b).le) hRP hOP (J.comp D.deformation.ψ) hJψ
    J hJι hJb hJd hJψ
  have hdQ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jQ₀ (D.chart.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.chart.C jQ₀ τQ₀ hLQ₀
  have hsQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint D.chart D.chart jQ jQ₀ :=
    hMNβ J ⟨hJι, hJb⟩ hJd hJψ jQ₀ ⟨⟨τQ₀, hLQ₀⟩, hdQ₀⟩ ⟨hspan, φ, hφ1, hφ2⟩
  obtain ⟨-, hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.span_eq_and_sub_mem_of_samePoint D.chart hsQ
  have hscQ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jQ jQ₀ := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.valuation_constantCoeff_lt_one Vp hdQ₀ (hmod s)
  have hdQ₀0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.chart.C jQ jQ₀ = 0 := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.untiltNorm_eq_zero_of_mem Vp (hmod _), zero_div]
  have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp D.chart_isStrict hLP hdP
  set r := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (D.chart.C.equation p)) (j (∏ l, D.chart.C.coord l ^ D.exponents l)) with hrdef
  have hr1 : r < 1 := by rw [hr.1]; exact hr.2
  have hπr : Vp.v (∏ i, τP i ^ D.chart.C.α i) = r ^ X.r0 := by
    rw [hr.1, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, D.chart_isStrict.2.2.2.1 i, ← pow_mul, mul_comm]
  have hr0 : 1 ≤ X.r0 := le_trans (Nat.le_add_left 1 (2 * X.n)) X.r0_ge
  have hπpos : 0 < Vp.v (∏ i, τP i ^ D.chart.C.α i) := pos_iff_ne_zero.2 fun h0 => hLP.2.1 (Vp.eq_zero _ h0)
  have hrpos : 0 < r := by
    rcases (zero_le : (0 : ℝ≥0) ≤ r).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (by omega)] at hπr; exact absurd hπr (ne_of_gt hπpos)
  have hπle : Vp.v (∏ i, τP i ^ D.chart.C.α i) ≤ r := by
    rw [hπr]; exact pow_le_of_le_one (zero_le : (0 : ℝ≥0) ≤ r) hr1.le (by omega)
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val r hrpos hr1.le
  have hdQ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.chart.C jQ jQ₁ < 1 := lt_of_le_of_lt hd hr1
  obtain ⟨-, hult⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp D.chart.n D.chart.S hAC D.chart.C jQ jQ₀ jQ₁ τQ τQ₀ τ₁ hLQ hLQ₀ hL₁ hscQ₀ hc
    (by rw [hdQ₀0]; exact zero_lt_one) hdQ1
  have hQ₀Q₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jQ₀ jQ₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.chart.C jQ₀ jQ₁ ≤ Vp.v ϖ :=
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_symm Vp hscQ₀) hc, by
      rw [hϖ]; exact hult.trans (max_le (by rw [hdQ₀0]; exact zero_le) hd)⟩
  have hβ' : ∀ b, Vp.v ((-β) b) < 1 := fun b => by rw [Pi.neg_apply, Valuation.map_neg]; exact hβ b
  obtain ⟨jβ', hmv', -, hdist', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.existsMoveLift Vp D.baseChart.n D.baseChart.S hAC D.baseChart.C Bs.N (jQ₁.comp D.baseLift.L.Φ) _ (-β) hN
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isPointLift_comp Vp D.baseLift.L hL₁) (fun b => (hβ' b).le)
  have hPT : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TransportsPoints Vp D.baseLift Bs.N (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.points_of_natural_of_base_invariant Vp D.chart.n D.baseChart.n 0 0 D.chart.S D.baseChart.S hAC D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation _ hN
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isTauOfNaturalChart_toLocalTranslation D.deformation 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesTorsorCoords_toLocalTranslation D.deformation 0 hN)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation)
  have hπϖ : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial D.chart.C τP) ≤ Vp.v ϖ := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial]; rw [hϖ]; exact hπle
  have hϖ1 : Vp.v ϖ < 1 := by rw [hϖ]; exact hr1
  obtain ⟨jP', τP', hLP', -, hSim', hscP, hdP'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isometry_on_chart Vp hAC D.chart.C D.baseLift Bs.N _ hinv hPT hLP hβ
    hRP hOP hLQ₀ hAQ₀ hRQ₀ hL₁ hπϖ hϖ1 hQ₀Q₁ hmv' hdist'
  obtain ⟨τB1, hlB1, hvB1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom Vp D.baseChart.C D.chart.C D.baseLift.L jQ₁ τ₁ hL₁
  obtain ⟨τB', hlB', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom Vp D.baseChart.C D.chart.C D.baseLift.L jP' τP' hLP'
  obtain ⟨hlβ, -, hdVβ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isMoveLift_properties Vp D.baseChart.C Bs.N hN (jQ₁.comp D.baseLift.L.Φ) jβ' τB1 (-β) hlB1 hmv'
  obtain ⟨hscβ, hdβP, -⟩ := hSim'
  set M := Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) with hMdef
  have hM1 : M < 1 := hL₁.2.2
  have hMpos : 0 < M := pos_iff_ne_zero.2 fun h0 => hL₁.2.1 (Vp.eq_zero _ h0)
  have hsup : Finset.univ.sup (fun i => Vp.v ((-β) i)) < 1 := by
    rw [Finset.sup_lt_iff (by simp)]
    exact fun i _ => hβ' i
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C (jQ₁.comp D.baseLift.L.Φ) jβ' < M ^ Bs.N := by
    rw [hdVβ, hvB1]; exact mul_lt_of_lt_one_right (pow_pos hMpos _) hsup
  have hd2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C jβ' (jP'.comp D.baseLift.L.Φ) < M ^ Bs.N :=
    lt_of_le_of_lt hdβP (pow_lt_pow_right_of_lt_one₀ hMpos hM1 (Nat.lt_succ_self _))
  have hMN1 : M ^ Bs.N ≤ 1 := pow_le_one₀ zero_le hM1.le
  obtain ⟨hsym1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp D.baseChart.n D.baseChart.S hAC D.baseChart.C (jQ₁.comp D.baseLift.L.Φ) jβ' jβ' τB1 τB1 τB1 hlB1 hlβ hlβ
    hmv'.1 hmv'.1 (lt_of_lt_of_le hd1 hMN1) (lt_of_lt_of_le hd1 hMN1)
  obtain ⟨-, hult2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp D.baseChart.n D.baseChart.S hAC D.baseChart.C jβ' (jQ₁.comp D.baseLift.L.Φ) (jP'.comp D.baseLift.L.Φ) τB1 τB1 τB'
    hlβ hlB1 hlB' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_symm Vp hmv'.1) hscβ (by rw [hsym1]; exact lt_of_lt_of_le hd1 hMN1)
    (lt_of_lt_of_le hd2 hMN1)
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C (jQ₁.comp D.baseLift.L.Φ) (jP'.comp D.baseLift.L.Φ) < M ^ Bs.N :=
    lt_of_le_of_lt hult2 (max_lt (by rw [hsym1]; exact hd1) hd2)
  obtain ⟨f, hf, hcρ⟩ := D.exists_reduction_comm
  have hspanΦ : ∀ j' : D.chart.S →+* WittVector p O,
      Ideal.span {j' (D.chart.C.equation p)} = Ideal.span {(j'.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)} := fun j' => by
    rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (D.baseLift.L.v_unit.map j')]
  have hdP'd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jP' (D.chart.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.chart.C jP' τP' hLP'
  have hmove : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart jQ₁ D.chart jP' := by
    refine ⟨D.baseChart, D.baseColors, D.baseExponents, jQ₁.comp D.baseLift.L.Φ, jP'.comp D.baseLift.L.Φ, D.baseChart_isStrict, D.baseChart_isOpenImmersion,
      ⟨⟨τB1, hlB1⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.baseChart.C _ τB1 hlB1⟩, ⟨⟨τB', hlB'⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.baseChart.C _ τB' hlB'⟩,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hcρ jQ₁ _ (hspanΦ jQ₁) (fun sB => by simp),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hcρ jP' _ (hspanΦ jP') (fun sB => by simp),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasSameCenter_trans Vp hmv'.1 hscβ, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp D.chart_isStrict jQ₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd₁ D.chart.C hL₁]
    exact_mod_cast hdB
  refine ⟨jP', ⟨⟨τP', hLP'⟩, hdP'd⟩, hscP, by rw [← hϖ]; exact hdP', ?_⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_symmetric p sB Bs s X ρ hO hMC hE O Vp hAC hF D.chart D.colors D.exponents D.chart_isStrict D.chart D.colors D.exponents D.chart_isStrict jQ₁ jP'
    ⟨⟨τ₁, hL₁⟩, hd₁⟩ ⟨⟨τP', hLP'⟩, hdP'd⟩ hmove

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.one_iso_of_inverse_chart (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsNaturalChartWithInvolution.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StrictChartMovesTransferToBalls.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.one_iso_of_inverse_chart_and_natural_iso p hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.natural_iso_of_natural_move p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.movesAreNatural p hB)) hB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ball_iso_of_inverse_chart (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsNaturalChartWithInvolution.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesTransferToBalls.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ball_iso_of_one_and_transitivity p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.one_iso_of_inverse_chart p hN hB) hB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.InverseChartIsomorphisms
