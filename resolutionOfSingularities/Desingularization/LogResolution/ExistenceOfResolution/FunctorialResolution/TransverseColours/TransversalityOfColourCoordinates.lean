import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.RegularStalk
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.NoetherianStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.GoodLocusPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.StalkUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.TransversalityOfColourCoordinates
open AlgebraicGeometry CategoryTheory Topology

universe u

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.instIsNoetherianRingULiftZMod (p : ℕ) [Fact p.Prime] : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) :=
  isNoetherianRing_of_ringEquiv (ZMod p) ULift.ringEquiv.symm

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.transverse_of_colour_coordinates (hCol : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ColoredCoordinates.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TransferAlongChartModels.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ H hZ R _ _ MW MY hA hRT hMT hB hW hY hD hTR O _ _ _ Vp hAC hF1 w y hwy
  let a1 : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.intLocalizationToWitt p O).toAlgebra
  let a2 : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.primeFieldHom p O).toAlgebra
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation (T := T) (Θ := Θ) H.2.2.2.2.2.1 (y := y) ⟨O, _, _, _, Vp, hAC, hF1, hwy⟩
  have hAdm := H.2.2.2.2.2.2.2
  set U : W.Opens := ν ⁻¹ᵁ χ.c.opensRange with hUdef
  have hwU : w ∈ U := hm.2
  let wc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ := ⟨w, hwU⟩
  obtain ⟨j0, τb0, hCh0, hCorr0, ⟨P0, hP0ν, hP0c⟩, ⟨ρ0, hρ0, hρ0c⟩⟩ := hwy
  have hL1 : IsLocalRing (WittVector p O ⧸ Ideal.span {j0 (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hCh0.2
  have hL2 : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
  obtain ⟨Q0, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_lift_to_chart_preimage ν χ j0 P0 hP0ν
  have hQ0 : Q0.base (IsLocalRing.closedPoint _) = wc :=
    Subtype.ext (hP0c _ (IsLocalRing.isClosed_singleton_closedPoint _))
  have hfac0 : Q0 ≫ U.ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j0 := by rw [← Category.assoc]; exact hP0ν
  have hρ0y : ρ0.base (IsLocalRing.closedPoint O) = y := hρ0c _ (IsLocalRing.isClosed_singleton_closedPoint _)
  obtain ⟨Pu, τu, hc0, hu0, ht0, -, -⟩ := hD O Vp hAC hF1 j0 τb0 hCh0 hCorr0 hL1 hL2 Q0 ρ0 hfac0 hρ0
  rw [hQ0] at hu0
  rw [hρ0y] at ht0
  have hTR0 := hTR O Vp hAC hF1 Pu τu (MW.point wc) (MY.point y) hc0 hu0 ht0
  have hsE : Function.Surjective R.quotientBoundaryMap := Ideal.quotientMap_surjective R.ringEquiv.surjective
  have hsP : Function.Surjective R.quotientPrimeMap := Ideal.quotientMap_surjective R.ringEquiv.surjective
  obtain ⟨qW, hqW⟩ := hsE (R.doubleChart.ι R.doubleChart.πR)
  obtain ⟨xW, rfl⟩ := Ideal.Quotient.mk_surjective qW
  obtain ⟨qY, hqY⟩ := hsP (R.doubleChart.ιb R.doubleChart.πRb)
  obtain ⟨xY, rfl⟩ := Ideal.Quotient.mk_surjective qY
  have hφW : ∀ w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ, MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w').hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ w' trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ xW))) =
      ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) := fun w' => hMT.1 w' R.doubleChart.πR xW hqW.symm
  have hφY : ∀ y', MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y').hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y' trivial
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb xY))) = ((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField) := fun y' => hMT.2 y' R.doubleChart.πRb xY hqY.symm
  have hGood : ∀ y', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb) y' := by
    intro y'
    obtain ⟨h1, m, z, h2, h3, h4, -, -⟩ := hAdm.2.2.1 y'
    exact ⟨h1, m, z, h2, h3, h4⟩
  have hclosed : ∀ n, IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n) := fun n =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.noetherianSpace_and_isClosed_stages p s T H.1 tb.Vb (tb.colour χ.C L) Jb hAdm.2.1 Θ.m).2 n
  have hUY : ∀ y', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MY.point y') ((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField) ↔ ∀ n, y' ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n := hY.2
  have hne : ((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.ne_zero_of_goodLoc_generic MY _ _ (hGood _) hUY
  have hsncY := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.isStrictNormalCrossingsPrincipal_of_goodLoc MY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb) hclosed y (hGood y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb xY) _ hne hφY hUY
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π) (hY.1 y).2
  have hsncW := hTR0.1.mpr hsncY.1
  have hπRmem : ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) ∈ MW.point wc := by rw [← hφW wc]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.mem_pt_toFunctionField MW wc _
  have hZw : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MW.point wc) ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) := fun h => (hW.2 wc).mp h hm.1
  have h1 : (1 : R.GenericField) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π (MW.point wc) := by
    rw [(hW.1 wc).2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.one_notMem_spanIn_of_not_isUnitIn hπRmem hZw
  obtain ⟨C, Cb, hr, hC, hCb, hnorm⟩ := hTR0.2 h1 hsncW
  obtain ⟨hreg, m, z', hspan, hdim, κ, hκ, hz'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.regular_stalk_of_snc_coordinates (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π) wc C hC
  obtain ⟨b', ι', hb', hι', hcol⟩ := hCol R.SpecialField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) MY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb) y
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb xY) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π) (hGood y)
    (fun y' => by simp only [hφY y', hUY y', not_forall_not]) (by rw [(hY.1 y).2, hφY y]) Cb hCb
  let e := U.stalkIso wc
  let eR := e.commRingCatIsoToRingEquiv
  have heR : ∀ a, eR a = e.hom a := fun _ => rfl
  have hinv : ∀ a, U.ι.stalkMap wc (e.hom a) = a := by
    intro a
    rw [← U.stalkIso_inv wc]
    exact Iso.hom_inv_id_apply e a
  refine ⟨IsRegularLocalRing.of_ringEquiv eR, m, fun i => e.hom (z' i), C.r, κ, fun i => b' (Fin.cast hr i),
    ?_, ?_, hκ, ?_, ?_, ?_⟩
  · have : (Set.range fun i => e.hom (z' i)) = eR '' Set.range z' := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Ideal.map_span, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eR
  · rw [← ringKrullDim_eq_of_ringEquiv eR]; exact hdim
  · intro i w'' h hnu
    by_contra hz
    apply hnu
    have hw''U : w'' ∈ U := h.mem_open U.isOpen hwU
    let wc'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ := ⟨w'', hw''U⟩
    have hsp : wc'' ⤳ wc := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.specializes_iff_in_open U wc'' wc).mpr h
    have hle := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_iff_modelPoint_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) MW wc'' wc).1).mp hsp
    have huπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MW.point wc'') ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) := (hW.2 wc'').mpr hz
    have heu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.isUnitIn_logCoordinate hle hπRmem (hW.1 wc).2 C hC huπ i
    have hU1 : IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.stalkSpecializes hsp (z' (κ i))) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.isUnit_stalkSpecializes_iff_exists_inverse_in_modelPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) MW wc wc'' hsp, hz' i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates.boundaryEquation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn heu.1]
      exact heu
    have key := Scheme.Hom.stalkSpecializes_stalkMap_apply U.ι wc'' wc hsp (e.hom (z' (κ i)))
    rw [hinv] at key
    have hX : IsUnit ((U.stalkIso wc'').inv
        (W.presheaf.stalkSpecializes (U.ι.base.hom.map_specializes hsp) (e.hom (z' (κ i))))) := by
      rw [U.stalkIso_inv wc'']; exact (congrArg IsUnit key).mpr hU1
    have hX' := hX.map (U.stalkIso wc'').hom.hom
    have hid : ∀ x, (U.stalkIso wc'').hom.hom ((U.stalkIso wc'').inv.hom x) = x := fun x => by
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
    convert hX' using 1
    exact (hid _).symm
  · refine ⟨fun n => Fin.cast hr.symm (ι' n), (Fin.cast_injective _).comp hι', fun n y' h' => ?_⟩
    have : Fin.cast hr (Fin.cast hr.symm (ι' n)) = ι' n := by ext; simp
    simp only [this]
    exact hcol n y' h'
  · intro i j τb hCh hCorr hL1' hL2' P' ρ' hP' hρ' h h'
    obtain ⟨Q, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_lift_to_chart_preimage ν χ j P' hP'
    have hfac : Q ≫ U.ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by rw [← Category.assoc]; exact hP'
    obtain ⟨Pu', τu', hc', hu', ht', hnW, hnY⟩ := hD O Vp hAC hF1 j τb hCh hCorr hL1' hL2' Q ρ' hfac hρ'
    have hsp : Q.base (IsLocalRing.closedPoint _) ⤳ wc := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.specializes_iff_in_open U _ wc).mpr h
    have hle := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_iff_modelPoint_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) MW _ wc).1).mp hsp
    have hN := hnorm Pu' τu' _ _ hc' hu' ht' hle i
    have key := Scheme.Hom.stalkSpecializes_stalkMap_apply U.ι _ wc hsp (e.hom (z' (κ i)))
    rw [hinv] at key
    have hL : (Scheme.stalkClosedPointTo (Q ≫ U.ι)).hom (W.presheaf.stalkSpecializes h (e.hom (z' (κ i)))) =
        (Scheme.stalkClosedPointTo Q).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.stalkSpecializes hsp (z' (κ i))) := by
      rw [Scheme.stalkClosedPointTo_comp]
      exact congrArg (fun a => (Scheme.stalkClosedPointTo Q).hom a) key
    apply NNReal.coe_injective
    rw [hL, ← hnW, ← hnY, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.toFunctionField_stalkSpecializes, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.toFunctionField_stalkSpecializes, hz' i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates.boundaryEquation, hb']
    exact hN

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.TransversalityOfColourCoordinates
