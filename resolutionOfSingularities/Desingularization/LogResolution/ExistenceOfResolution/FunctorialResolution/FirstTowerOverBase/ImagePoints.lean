import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ClosedPointRange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.EquivariantRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeAsEqualityLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.UntiltIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ImagePoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_ideal (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er)
    (hπ0 : U.X0.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.e0) (W : U.X0.V.affineOpens) :
    U.X0.π.ideal W ^ (κ.N - 1) ≤ ((Er.idealSupParamPow κ.N).comap U.e0).ideal W := by
  rw [hπ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, Ideal.span_singleton_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.comap_sup,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply]
  apply le_sup_of_le_right
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, map_pow, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_parameterIdeal (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er)
    (hπ0 : U.X0.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.e0) (W : U.X0.V.affineOpens) :
    U.X0.π.ideal W ^ (κ.N - 1) ≤ ((Er.paramPowIdeal κ.N).comap U.e0).ideal W := by
  rw [hπ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, Ideal.span_singleton_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, map_pow,
    map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_firstTowerMap (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (J : Er.EE.IdealSheafData) :
    J.comap U.firstTowerToBase = (J.comap U.e0).comap (U.T1.toBase κ.L) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase
  exact Scheme.IdealSheafData.comap_comp J (U.T1.toBase κ.L) U.e0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.image_points_eq_of_move (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeIsEqualityLocus U)
    (hπ0 : U.X0.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.e0) (hN : 1 ≤ κ.N)
    (hπV1 : U.firstOpen.π = U.X0.π.comap (U.ι ≫ U.T1.toBase κ.L)) [IsOpenImmersion U.ι]
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (U.T1.level κ.L).2.V p) (j' : χ'.S →+* WittVector p O)
    (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.X0.V p) (LB : Fin 1 → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ) (hB : χB.IsStrictWithColours U.X0 LB γB)
    (hoB : IsOpenImmersion χB.c) (jB jB' : χB.S →+* WittVector p O) (hjB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB) (hjB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB')
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (U.ι ≫ U.T1.toBase κ.L) χ j χB jB) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (U.T1.toBase κ.L) χ' j' χB jB')
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jB jB') (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j U.firstOpen.π ^ κ.N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_firstTowerMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_firstTowerMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp _ _ χ' j' χB jB' hQ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp _ _ χ' j' χB jB' hQ]
  have := hoB
  have hπB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j U.firstOpen.π ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB (χB.C.equation p)) (jB (∏ i, χB.C.coord i ^ χB.C.α i)) : ℝ) := by
    rw [hπV1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp _ _ χ j χB jB hP]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le_of_span Vp χB jB _ _ hB.2.2.2.2.1
  have hdP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) <
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB (χB.C.equation p)) (jB (∏ i, χB.C.coord i ^ χB.C.α i)) : ℝ) ^ (κ.N - 1 + 1) := by
    rw [Nat.sub_add_cancel hN]
    exact hd.trans_le (pow_le_pow_left₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_nonneg Vp χ j _) hπB _)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_const_on_ball Vp hAC χB U.X0.π _ (κ.N - 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_ideal U hπ0) _ hB.2.2.2.2.1 jB jB' hjB hjB' hSC hdP,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_const_on_ball Vp hAC χB U.X0.π _ (κ.N - 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_parameterIdeal U hπ0) _ hB.2.2.2.2.1 jB jB' hjB hjB' hSC hdP]
  have hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (U.T1.toBase κ.L) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j χB jB := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff U.ι (U.T1.toBase κ.L) χ j χB jB).1 hP
  have eI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (U.T1.toBase κ.L) ((Er.idealSupParamPow κ.N).comap U.e0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j χB jB hP'
  have eT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (U.T1.toBase κ.L) ((Er.paramPowIdeal κ.N).comap U.e0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j χB jB hP'
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_firstTowerMap] at eI eT
  rw [← eI, ← eT]
  have hloc : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι).C.equation p)})) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  have hx0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j).base (@IsLocalRing.closedPoint _ _ hloc) ∈ Set.range U.ι.base :=
    ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base (@IsLocalRing.closedPoint _ _ hloc),
      (congrArg (fun g => g.base (@IsLocalRing.closedPoint _ _ hloc)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen χ U.ι j)).symm⟩
  obtain ⟨W, hxW, hWeq⟩ := (hR _).1 hx0
  have h : ∀ y, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j).base y ∈ W.1 := fun y =>
    ((@IsLocalRing.specializes_closedPoint _ _ hloc y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j).continuous).mem_open W.1.isOpen hxW
  have a1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_sSup Vp ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) W (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j h
  have a2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_sSup Vp ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase) W (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) j h
  rw [hWeq] at a1
  exact a1.trans a2.symm

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ImagePoints
