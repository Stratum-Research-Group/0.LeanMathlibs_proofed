import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentContinuity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartPointsOnOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.JetNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.StrictChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.offLocus_projection_eq_basicOpen {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal = E.EE.basicOpen E.boundaryFunction := by
  ext x
  change x ∉ (E.boundaryIdeal.support : Set E.EE) ↔ x ∈ E.EE.basicOpen E.boundaryFunction
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq, not_not]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponentFunctionRealizedByModel_of_tower (p : ℕ) [Fact p.Prime] (hTow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerExists.{u} p) (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentFunctionRealizedByModel.{u} p := by
  intro Tr hR E n hdim hr0 M hM
  obtain ⟨X0, e, he_s, he_π, he_Tm, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_window_data_of_rooted_setup p E n hdim (by omega)
  have he_π' : X0.π = E.boundaryIdeal.comap e.hom := he_π
  set N := M + 2 with hN
  set L := X0.r0 * (N - 1) + 1 with hL
  have hM1 : ∀ U : X0.V.affineOpens, X0.π.ideal U ^ (N - 1) ≤ ((E.idealSupParamPow N).comap e.hom).ideal U := by
    intro U
    rw [he_π]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.principalIdealSheaf_pow_le_comap e.hom _ (N - 1) _ le_sup_right U
  obtain ⟨Θ1, D1, T1, J1, K1, hT1⟩ := hTow Tr hR 1 X0 _ (N - 1) hM1 L
  have hst := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower Tr hT1 L le_rfl
  let XW := (T1.level L).2
  let ρW : XW.V ⟶ E.EE := T1.toBase L ≫ e.hom
  haveI hnoeth := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.windowData_noetherian XW).1
  let O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen ((E.idealSupParamPow N).comap ρW) ((E.paramPowIdeal N).comap ρW)
  let V1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData XW O
  let ρ1 : V1.V ⟶ E.EE := O.ι ≫ ρW
  have hover : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup E N V1 ρ1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (O.ι ≫ T1.toBase L ≫ e.hom) ≫ E.s = O.ι ≫ (T1.level L).2.str
      rw [Category.assoc, Category.assoc, he_s, hst.2.2]
    · change ((T1.level L).2.π).comap O.ι = _
      rw [hst.1, he_π, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
      all_goals rfl
    · change ((T1.level L).2.Tm).comap O.ι = _
      rw [hst.2.1, he_Tm, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
      all_goals rfl
    · change E.I.comap ρ1 ≤ (E.paramPowIdeal N).comap ρ1
      refine (Scheme.IdealSheafData.comap_mono ρ1 (le_sup_left : E.I ≤ E.idealSupParamPow N)).trans (le_of_eq ?_)
      exact (Scheme.IdealSheafData.comap_comp _ _ _).trans
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.comap_equalizerOpen _ _).trans (Scheme.IdealSheafData.comap_comp _ _ _).symm)
  obtain ⟨⟨Ka, Kb, hKab⟩, -⟩ := hK E N (M - 1) (by omega) (by omega) _ V1 ρ1 hover
  have hπW : XW.π = E.boundaryIdeal.comap ρW := by
    rw [hst.1, he_π']; exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((E.idealSupParamPow N).comap ρW) := by
    have h := hInv Tr hR 1 X0 _ (N - 1) hM1 L Θ1 D1 T1 J1 K1 hT1 (by omega)
    rwa [← Scheme.IdealSheafData.comap_comp] at h
  haveI hprop : IsProper (T1.toBase L) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map hR hT1 L le_rfl
  have hiso : IsIso ((T1.toBase L) ∣_ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.isIso_towerMap_restrict_offLocus hR hT1 L le_rfl
  have hG : e.hom ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement, he_π']
  have hρiso : IsIso (ρW ∣_ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal) := by
    show IsIso ((T1.toBase L ≫ e.hom) ∣_ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal)
    rw [morphismRestrict_comp]
    have h3 : IsIso (T1.toBase L ∣_ (e.hom ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal)) := by rw [hG]; exact hiso
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 inferInstance
  refine ⟨XW.V, ρW, Ka.map O.ι, ⟨inferInstance, ?_⟩, fun P hP => ?_⟩
  · have : IsIso (ρW ∣_ E.EE.basicOpen E.boundaryFunction) := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.offLocus_projection_eq_basicOpen]; exact hρiso
    infer_instance
  obtain ⟨hA, hS, hstr, hc, ha, hf, h0, h1⟩ := hP
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished P.valuation (P.point (P.chart.C.equation p)) := hc.2
  obtain ⟨σ, hσ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_lift_of_universallyClosed P.valuation _ hD ρW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement E.boundaryIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint P.chart P.point)
    (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.genericPoint_mem_offLocus P.valuation P.chart E.boundaryIdeal E.colorDivisor hstr P.point hc x)
  obtain ⟨χW, Lc, γ, jW, hχW, -, hjW, hImW, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_strictChart_point_of_morphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) XW E.boundaryIdeal ρW hπW E.colorDivisor P.valuation hA hS P.chart P.point hstr hc σ hσ
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χW jW ((E.idealSupParamPow N).comap ρW) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χW jW ((E.paramPowIdeal N).comap ρW) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap P.valuation ρW _ χW jW P.chart P.point hImW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap P.valuation ρW _ χW jW P.chart P.point hImW]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltIdealNorm_sup_of_eq_zero P.valuation P.chart P.point hc E.I (E.paramPowIdeal N) hf
  haveI hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished P.valuation _ hjW.2
  have hz0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltPoint_mem_eqOpen_of_norm_eq N XW ρW hEC hπW P.valuation χW hχW jW hjW heq (IsLocalRing.closedPoint _)
    (fun y => IsLocalRing.specializes_closedPoint y)
  have hr : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χW jW).base ⊆ Set.range O.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ((IsLocalRing.specializes_closedPoint y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χW jW).continuous).mem_open O.isOpen hz0
  haveI hqc : @QuasiCompact V1.V XW.V O.ι := (inferInstance : QuasiCompact (O.ι : O.toScheme ⟶ XW.V))
  haveI hoi : @IsOpenImmersion V1.V XW.V O.ι := (inferInstance : IsOpenImmersion (O.ι : O.toScheme ⟶ XW.V))
  obtain ⟨χV, LV, γV, jV, hχV, hoiV, hjV, hImV⟩ :=
    @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.exists_chart_point_on_open p _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) _ XW V1 O.ι hoi (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.isWindowDataHom_restrictWindowData XW O).1.2.1 P.Coefficients _ _ _ P.valuation hA hS χW Lc γ hχW jW
      hjW hr
  have hIm1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ1 χV jV P.chart P.point := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp hImV hImW
  have hK1 := (hKab.2.2.2.2 P.Coefficients P.valuation hA hS χV jV P.chart P.point hstr hjV hc ha hIm1).1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χV O.ι, jV, hjV, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff O.ι ρW χV jV P.chart P.point).1 hIm1, ?_⟩
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χV O.ι) jV (Ka.map O.ι) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χV jV Ka :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_chartCompOpen P.valuation χV O.ι jV _).trans (congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χV jV) (@_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.comap_map_of_isOpenImmersion V1.V XW.V O.ι hoi hqc Ka))
  rw [hn, hK1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.firstJetNorm_eq_max_of_good P ⟨hA, hS, hstr, hc, ha, hf, h0, h1⟩ N M hM (by omega)]
  push_cast
  rw [max_assoc, max_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.logRatioExtendsToCompactSpace_of_berkovichExponentModel (p : ℕ) [Fact p.Prime] (hBerk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModel.{u} p) (hTow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerExists.{u} p) (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LogRatioExtendsToCompactSpace.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponent_continuity_of_models hBerk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponentFunctionRealizedByModel_of_tower p hTow hInv hK)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels
