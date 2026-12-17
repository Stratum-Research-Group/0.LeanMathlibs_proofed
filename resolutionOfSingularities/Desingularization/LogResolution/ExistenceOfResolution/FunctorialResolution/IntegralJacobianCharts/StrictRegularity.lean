import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumns
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenStructures
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ChartGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.IndependenceOfDerivations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.PrincipalityAtStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.RegularQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.StratificationOfTowerInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.StalkDerivationData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.StrictRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsPinnedJacobianData_of_generators {p : ℕ} [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsJacobianChartGenerators.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsPinnedJacobianData.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2
  have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.isOver_of_twoTowerHypotheses hH
  obtain ⟨-, hOK, -, -, hU⟩ := hH
  have hT2 := hU.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower Tr hT2 κ.L' le_rfl
  have hx1' : (U.T2.toBase κ.L').base x ∈ (U.firstOpen.π.support : Set U.firstOpen.V) := by
    have h := hx2
    rw [hst.1, Scheme.IdealSheafData.support_comap] at h
    exact h
  obtain ⟨U0, χ, M, AA, gv, τ, Tl, g, hoi, hD, hgv⟩ :=
    hA Er κ.N κ.h (by have := hOK.2.2.1; omega) hOK.2.2.1 _ U.firstOpen U.firstOpenToBase hO _ hx1'
  refine ⟨U0, χ, M, AA, gv, _, Tl, g, hD.1, hoi, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pinnedGenerators_restrict_boundaryFunction hD, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.stalkPullback_restrict_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, Scheme.Hom.comp_appTop]
    rfl
  · intro a
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.inStalk_stalkPullback (U.T2.toBase κ.L') x U0 hD.1 (Er.I.comap U.firstOpenToBase) (gv a) (hgv a)
    rw [← Scheme.IdealSheafData.comap_comp] at h
    exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.exists_pinned_jacobian_data (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsPinnedJacobianData.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsPinnedJacobianData_of_generators _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.exists_jacobian_chart_generators

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.jacobianDataFirstOrderPoints_of_pointMap {p : ℕ} [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMapExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataFirstOrderPoints.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv
  obtain ⟨O, i1, i2, i3, Vp, hAC, hSF, χ', j', hch', himg1, hU, hall⟩ :=
    hM Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv
  obtain ⟨j, Jg, rr, ss, hj, himg, -, hGG, hgrel, hAA, -, hτpt⟩ :=
    hD.2.2.2.2.2.2 O Vp hAC hSF χ' j' hch' himg1 hU
  have himg' := himg
  obtain ⟨h, -⟩ := himg'
  obtain ⟨w, Φ, hw, hloc, hpt, hgx, hτ0, hτm, hI, hcol⟩ := hall j Jg hj himg hGG h
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain Vp
  have hξ0 : j (χ.C.equation p) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.ne_zero_of_isDistinguished Vp hj.2
  have hdom : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hj.2).2.1
  have hlr : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := by
    have hv := @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.valuationRing_untiltRing p _ O _ _ _ Vp _ hj.2 hdom
    exact ValuationRing.isLocalRing _
  have hτ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _ (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ)) = Ideal.Quotient.mk _ (j Tl) := by
    rw [hpt, hτpt, Ideal.quotEquivOfEq_mk]
  have hN : 1 ≤ κ.N := by have := hH.2.1.2.2.1; omega
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.stalk_derivation_datum_of_map _ _ _ _ _ _ _ _ _ _ hdom hlr (fun c hc => (mul_eq_zero.1 hc).resolve_right hξ0) Φ (j Tl) w
    (fun k => j (g k)) (fun k i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) i) hN hw rfl hloc hτ' (by rw [← hτ']; exact hτ0)
    (by rw [← hτ']; exact hτm) hI hcol hgx (fun k => ⟨rr k, ss k, hgrel k, fun i => ?_⟩) hgv
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _ (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (AA k i))) = _
  rw [hpt, hAA k i, Ideal.quotEquivOfEq_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.differentialPowerSeries_of_firstOrderPoints {p : ℕ} [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataFirstOrderPoints.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumnsEmbedding.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataDifferentialPowerSeries.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv f0 J _ _ hjac _ e he
  have hN : κ.h + 3 ≤ κ.N := by
    obtain ⟨-, hOK, -⟩ := hH
    exact hOK.2.2.1
  obtain ⟨Oy, _, _, _, ev, D, w, r, hloc, hw, hL, hA, hτ0, hτm, hI, hM, hgD⟩ :=
    hB Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv
  have hjac' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) ^ (κ.h + 1) ∈
      Ideal.span {((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA).submatrix f0 J).det} := by
    have h0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) ^ (κ.h + 1) ∈
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hjac] at h0
    exact h0
  obtain ⟨hem, hind⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivations_independent_of_jacobian_minor ev D w r hw hL hA _ hM (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA)
    (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) κ.N κ.h hN hτ0 hτm
    (fun k => hI _ (hgv k)) hgD f0 J hjac' e he
  obtain ⟨K, hK, n, ψ, hψ, hk, hlin⟩ := hG _ (U.T2.level κ.L').2 x hx2
  exact ⟨K, hK, n, ψ, hψ, hk, fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff _).1 (map_nonunit ψ _ (hem i)), hlin _ e hem hind⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.independent_columns_embedding (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumnsEmbedding.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.independent_columns_of_cohen_of_stratum_regular (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.exists_cohen_structure_charP p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.stratum_regular_quotient p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsJacobianChartDataPowerSeriesEnd_of_pinned {p : ℕ} [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsPinnedJacobianData.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataDifferentialPowerSeries.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsJacobianChartDataPowerSeriesEnd.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2
  obtain ⟨U0, χ, M, AA, gv, τ, Tl, g, hx, hoi, h1, h2, h3⟩ := hP Tr κ Er U hH hC x hx1 hx2
  exact ⟨U0, χ, M, AA, gv, τ, Tl, g, hx, h1, h2, h3, hD Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi h1 h2 h3⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsJacobianChartDataEnd_of_differentialPowerSeries {p : ℕ} [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataDifferentialPowerSeries.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsJacobianChartDataEnd.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_jacobian_chart_data_end_of_power_series_end (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsJacobianChartDataPowerSeriesEnd_of_pinned (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.exists_pinned_jacobian_data p) hD)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_differentialPowerSeries {p : ℕ} [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataDifferentialPowerSeries.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.regular_snc_transform_of_jacobian_chart_data p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.existsJacobianChartDataEnd_of_differentialPowerSeries hD)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_jacobianDataFirstOrderPoints {p : ℕ} [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataFirstOrderPoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_differentialPowerSeries (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.differentialPowerSeries_of_firstOrderPoints hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.independent_columns_embedding p))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_firstOrderPointMapExists {p : ℕ} [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMapExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_jacobianDataFirstOrderPoints (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.jacobianDataFirstOrderPoints_of_pointMap hM)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_firstOrderPointMoves {p : ℕ} [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMoves.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.strictRegularity_of_firstOrderPointMapExists (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderPointMapExists_of_moves hM)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.StrictRegularity
