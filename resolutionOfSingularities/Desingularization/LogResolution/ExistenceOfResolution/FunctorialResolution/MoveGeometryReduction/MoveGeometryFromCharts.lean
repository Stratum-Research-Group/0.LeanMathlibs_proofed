import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.StrictChartReading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LiftOfFractionHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.NaturalImageExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MoveGeometryFromCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.tiltCorrespondenceSmooth {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.TiltCorrespondenceSmooth.{u} p :=
  fun sB Bs s X ρ _ _ _ D tb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.tiltCorrespondenceOnNaturalCharts sB Bs s X ρ D tb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalImageExists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImageExists.{u} p := by
  intro sB Bs s X ρ _ _ _ D O _ _ _ Vp hAC _ j β J hj hβ hJ hD _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.exists_isNaturalImage D Vp hAC j β J hj hβ hJ hD

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalChartsCover_of {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalChartsCover.{u} p := by
  intro sB Bs s X ρ hO hMC hE z hz
  obtain ⟨χ, L, γ, χB, LB, γB, Ψ, hχ, hoi, hχB, hoiB, hf, hzr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_chartPair hS hO.2.1 z hz
  let B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p χB.C 0 χ.C :=
    { L := Ψ, v := Fin.elim0, av := fun a => Fin.elim0 a, uv := Fin.elim0, uv_unit := fun a => Fin.elim0 a,
      hv := fun a => Fin.elim0 a }
  obtain ⟨S₁, _, ⟨G₀⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_etaleDeformationData B Bs.N
  obtain ⟨g, tS, uu, hge, htFF, htΦ, hu, hts, hus⟩ :=
    hL sB Bs s X ρ hO hMC hE χ L γ hχ hoi χB LB γB hχB hoiB B hf S₁ G₀
  obtain ⟨G⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.deformationData_of Bs.one_le_N G₀ g tS uu hge htFF htΦ hu hts hus
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.mk χ L γ hχ hoi χB LB γB hχB hoiB B hf S₁ G, hzr⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalLiftExists_of_regular (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftRegular.{u} p) (hOff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftOffBoundary.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftExists.{u} p := by
  intro sB Bs s X ρ hO hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf S₁ _ G₀
  by_cases hZ : IsUnit (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))
  · exact hOff sB Bs s X ρ hO hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf hZ S₁ G₀
  obtain ⟨g₀, hg, hdom, T, hFF, hΦ, hreg, hunit⟩ :=
    hR sB Bs s X ρ hO hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf hZ S₁ G₀
  have := hdom
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hL.2.1
  obtain ⟨f, hfin⟩ := hL.2.2.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.natural_lift_of_fraction_hom G₀ f hfin g₀ hg T hFF hΦ hreg hunit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.movesLocallyTiltSmooth_of_naturalCharts {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalChartsCover.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.TiltCorrespondenceSmooth.{u} p)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImageExists.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImagesAreMoves.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesAreNatural.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesLocallyTiltSmooth.{u} p := by
  intro sB Bs s X ρ hO hMC hEq z hz
  obtain ⟨D, hzD⟩ := hC sB Bs s X ρ hO hMC hEq z hz
  refine ⟨D.chart, D.colors, D.exponents, D.chart_isStrict, D.chart_isOpenImmersion, hzD, fun tb => ?_⟩
  obtain ⟨R, a, b, Sg, ha, hb, has, hbs, hcol, hfwd, hbwd⟩ := hT sB Bs s X ρ hO hMC hEq D tb
  refine ⟨R, a, b, Sg, ha, hb, has, hbs, hcol, ?_, ?_⟩
  · intro O _ _ _ Vp hAC hSF ρ' hρ' τb hτ hTP
    obtain ⟨β, τb'', hβ, hb'', hrel⟩ := hfwd O Vp hAC hSF ρ' hρ' τb hτ hTP
    refine ⟨τb'', hb'', hrel.1 hTP, fun j hj hcorr => ?_⟩
    obtain ⟨⟨τ₀, hl⟩, hd⟩ := hj
    obtain ⟨J, hJι, hJb, hJd, hJm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation hAC Bs.one_le_N j τ₀ β hl hd
      (fun i => (hβ i).le)
    obtain ⟨j', hj', himg⟩ :=
      hI sB Bs s X ρ hO hMC hEq D O Vp hAC hSF j β J ⟨⟨τ₀, hl⟩, hd⟩ hβ ⟨hJι, hJb⟩ hJd hJm
    exact ⟨j', hj', hrel.2 j ⟨⟨τ₀, hl⟩, hd⟩ hcorr J ⟨hJι, hJb⟩ hJd j' himg,
      hM sB Bs s X ρ hO hMC hEq D O Vp hAC hSF j β J j' ⟨⟨τ₀, hl⟩, hd⟩ hβ ⟨hJι, hJb⟩ hJd hJm hj' himg⟩
  · intro O _ _ _ Vp hAC hSF j τb hj hcorr jQ hjQ hmove
    obtain ⟨β, hβ, hall⟩ := hE sB Bs s X ρ hO hMC hEq D O Vp hAC hSF j jQ hj hjQ hmove
    obtain ⟨ρ', hρ', ha', τb'', hb'', hrel⟩ := hbwd O Vp hAC hSF τb β ⟨j, hj, hcorr⟩ hβ
    obtain ⟨⟨τ₀, hl⟩, hd⟩ := hj
    obtain ⟨J, hJι, hJb, hJd, hJm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation hAC Bs.one_le_N j τ₀ β hl hd
      (fun i => (hβ i).le)
    obtain ⟨j', hj', himg⟩ :=
      hI sB Bs s X ρ hO hMC hEq D O Vp hAC hSF j β J ⟨⟨τ₀, hl⟩, hd⟩ hβ ⟨hJι, hJb⟩ hJd hJm
    exact ⟨ρ', hρ', ha', j', τb'', hj', hall J ⟨hJι, hJb⟩ hJd hJm j' hj' himg,
      hrel.2 j ⟨⟨τ₀, hl⟩, hd⟩ hcorr J ⟨hJι, hJb⟩ hJd j' himg, hb''⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.moveGeometry_of_movesLocallyTiltSmooth (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesLocallyTiltSmooth.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedBySmoothCorrespondences.{u} p := by
  intro sB Bs s X ρ hO hMC hV z hz
  obtain ⟨χ, L, γ, hχ, hoi, hzr, hT⟩ := hC sB Bs s X ρ hO hMC hV z hz
  refine ⟨χ, L, γ, hχ, hoi, hzr, fun tb => ?_⟩
  obtain ⟨R, a, b, Sg, ha, hb, has, hbs, hcol, hPts, hEv⟩ := hT tb
  refine ⟨R, a, b, Sg, ha, hb, has, hbs, hcol, hPts, ?_⟩
  intro O _ _ _ Vp hAC hSF j τb hj hc χQ LQ γQ hQ jQ hjQ hm
  obtain ⟨jq, hjq, hsq, hm'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.read_on_strict_chart hV Vp hAC hSF hχ hoi hj hQ hjQ hm
  obtain ⟨ρ', hρS, hρa, j', τb', hj', hsame, hcorr, hρb⟩ := hEv O Vp hAC hSF j τb hj hc jq hjq hm'
  exact ⟨ρ', hρS, hρa, j', τb', hj', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans hsq hsame, hcorr, hρb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.moveGeometry_of_naturalCharts {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalChartsCover.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.TiltCorrespondenceSmooth.{u} p)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImageExists.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalImagesAreMoves.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MovesAreNatural.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedBySmoothCorrespondences.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.moveGeometry_of_movesLocallyTiltSmooth p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.movesLocallyTiltSmooth_of_naturalCharts hC hT hI hM hE)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.moveGeometry_of_strictCharts {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftRegular.{u} p) (hOff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftOffBoundary.{u} p)
    (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedBySmoothCorrespondences.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.moveGeometry_of_naturalCharts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalChartsCover_of hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalLiftExists_of_regular p hR hOff)) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.tiltCorrespondenceSmooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalImageExists p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.naturalImagesAreMoves p)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.movesAreNatural p hBT)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MoveGeometryFromCharts
