import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TubeMoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TubePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.ExistsStrictChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOffSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.MovesWithinCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.CentresOfRealizingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.TubeMoves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.realizes_upstairs_chart {p : ℕ} [Fact p.Prime] {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V)
    (hOv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (UB : Bs.X.V.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
    {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleBaseModel Bs X ρ UB MB MV B)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ) (hχB : χB.IsStrictWithColours Bs.X LB γB)
    (hrB : Set.range χB.c.base ⊆ (UB : Set Bs.X.V)) (jB' : χB.S →+* WittVector p O) (hjB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB')
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hQB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MB Q χB jB') (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j' : χ'.S →+* WittVector p O)
    (hImg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ' j' χB jB') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV Q χ' j' := by
  have : IsDomain (WittVector p O ⧸ Ideal.span {Q.ξ}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) Q.dist
  obtain ⟨hI, hc⟩ := hImg
  obtain ⟨hB, hRB⟩ := hQB
  have hh : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (hI.trans hB)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') ≫ ρ =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB' := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp hI hB]
    simp only [Category.assoc]
    rw [hc]
  have hg : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB') ⁻¹ᵁ UB = ⊤ := by
    rw [eq_top_iff]
    intro z _
    show (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB').base z ∈ (UB : Set Bs.X.V)
    apply hrB
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hhW : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (hI.trans hB)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') ⁻¹ᵁ
      (ρ ⁻¹ᵁ UB) = ⊤ := by
    show ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (hI.trans hB)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') ≫ ρ) ⁻¹ᵁ UB = ⊤
    rw [hh]
    exact hg
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.map_genericPointOfSpec_not_mem_support Bs.X Vp χB LB γB hχB jB' hjB' hB
  obtain ⟨U, hU, hiso⟩ := hOv.2.2.1
  have hρy : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hhW).1 =
      (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB').base
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (ξ := Q.ξ)) := by
    rw [← hh, Scheme.Hom.comp_apply]
    rfl
  have hyU : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hhW).1 ∈ U := by
    rw [← SetLike.mem_coe, hU, hρy]
    exact hoff
  have hy : (ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hhW) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hg := by
    apply UB.ι.isOpenEmbedding.injective
    have e : UB.ι.base ((ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hhW)) = ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint _ hhW).1 :=
      morphismRestrict_base_coe ρ UB _
    rw [e, hρy]
    rfl
  exact ⟨hI.trans hB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isRealizedPoint_of_factor ρ UB MB MV hPk.2.1 _ _ hh hg hhW hRB
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.stalkMap_surjective_of_isIso_restrict ρ U hiso UB _ hyU) hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.isCenterOfLift_closedPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) [IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base (IsLocalRing.closedPoint _)) := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j, Category.comp_id _, fun x hx => ?_⟩
  have e : x.asIdeal = IsLocalRing.maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx)
  have e2 : x = IsLocalRing.closedPoint _ := PrimeSpectrum.ext e
  rw [e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.tube_moves (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TubeClosedUnderMoves.{u} p := by
  intro sB Bs s X ρ hOv hCl UB _ _ Kf _ _ _ MB MV B hPk O _ _ _ Vp _ hAC hSF P hP Q hM
  obtain ⟨-, -, ⟨R, hR, hcR⟩, -⟩ := id hP
  obtain ⟨χ, L, γ, hoi, hsub, hgen, hSL, -, hφR⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_strict_chart_at_center (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.exists_strict_chart p) sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hAC hSF R hR P hP hcR
  obtain ⟨j, hj, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_chart_lift_of_centered_point p sB Bs s X ρ hOv hCl UB Kf MB MV B hPk R hR χ L γ hoi hsub hgen hSL hφR O Vp hAC
    hSF P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tube_point_over_base hPk hP) hcR
  have := hoi
  have hsub' : Set.range χ.c.base ⊆ ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := fun z hz => hsub (by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hz)
  obtain ⟨χB, LB, γB, jB, jB', hχB, hoiB, hrB, hjB, hjB', hImgP, hQB, hSC, hd⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.move_within_chart Bs X ρ hOv UB MB MV B hPk Vp hAC hSF χ L γ hSL hoi hsub' j hj P Q hr hM
  obtain ⟨χ', L', γ', j', -, -, hImg'⟩ :=
    hCl O Vp hAC hSF χ L γ hSL j hj χB LB γB jB jB' hχB hoiB hjB hjB' hImgP hSC hd
  have hRQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV Q χ' j' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.realizes_upstairs_chart Bs X ρ hOv UB MB MV B hPk Vp χB LB γB hχB hrB jB' hjB' Q hQB χ' j' hImg'
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {Q.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ Q.dist
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) := (Ideal.quotEquivOfEq hRQ.1).symm.isLocalRing
  obtain ⟨hw', hcw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.centre_of_realizing_chart MV Q χ' j' hRQ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.isCenterOfLift_closedPoint χ' j')
  exact ⟨hM.2.1.1, hM.2.1.2.1, ⟨MV.point ⟨_, hw'⟩, ⟨_, rfl⟩, hcw⟩, hM.2.1.2.2.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.TubeMoves
