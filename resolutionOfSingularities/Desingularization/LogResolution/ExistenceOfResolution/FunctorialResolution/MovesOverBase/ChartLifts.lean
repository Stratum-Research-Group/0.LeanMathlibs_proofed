import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.ModelIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.GermsToFunctionField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ValuationAndQuotientNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.CentrePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IntegralPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ValuationRingHoms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VanishingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.mem_support_of_mem_tube {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) {UB : Bs.X.V.Opens} [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] {MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    {MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleBaseModel Bs X ρ UB MB MV B)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] (x0 : (ρ ⁻¹ᵁ UB : Scheme.{u})) {P₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    (hP : P₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F MV.pointSpace) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P₀ (MV.point x0)) :
    (ρ ⁻¹ᵁ UB).ι.base x0 ∈ (X.π.support : Set X.V) := by
  obtain ⟨-, hC, hFX, hFπ, -, -⟩ := hK
  by_contra hz
  have hy : UB.ι.base ((ρ ∣_ UB).base x0) = ρ.base ((ρ ⁻¹ᵁ UB).ι.base x0) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hy0 : (ρ ∣_ UB).base x0 ∉ (Bs.X.π.comap UB.ι).support := by
    intro h
    apply hz
    rw [hO.2.1]
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      SetLike.mem_coe] at h ⊢
    rwa [← hy]
  have hcB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P₀ (MB.point ((ρ ∣_ UB).base x0)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.isCenterOf_of_dominates hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_of_compatible MB MV _ hC x0)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm B.F.X B.F.π P₀ < 1 := hP.2.2.2
  rw [hFX, hFπ] at hlt
  apply absurd hlt
  rw [not_lt]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨MB.point ((ρ ∣_ UB).base x0), ⟨_, rfl⟩, hcB, 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.one_mem_model_ideal MB _ _ hy0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.valuation_one_of_centre hcB).symm⟩
  rintro t ⟨R, -, hcR, f, hf, rfl⟩
  exact (hcR.2 f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.model_ideal_subset MB _ R hf)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_strict_chart_at_center (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsStrictChartAtCenter.{u} p := by
  intro sB Bs s X ρ hO _hCl UB _ _ Kf _ _ _ MB MV B hK O _ _ _ Vp _ _ _ R hR P₀ hP hc
  obtain ⟨x0, rfl⟩ := hR
  have hzs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.mem_support_of_mem_tube hO hK x0 hP hc
  have hzU : (ρ ⁻¹ᵁ UB).ι.base x0 ∈ ρ ⁻¹ᵁ UB := by
    show _ ∈ ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V)
    rw [← Scheme.Opens.range_ι]; exact ⟨x0, rfl⟩
  obtain ⟨χ, L, hoi, hzr, hsub, hd1, hd2, hft, hpi, hcol, hT⟩ :=
    hSC X.V X.str X.π X.B X.crs (ρ ⁻¹ᵁ UB) _ hzU hzs
  obtain ⟨γ, hα, hTm⟩ := hT X.Tm X.r0 X.Tm_inv X.Tm_pow
  have himg : ((χ.c ''ᵁ ⊤ : X.V.Opens) : Set X.V) = Set.range χ.c.base := by
    rw [Scheme.Hom.image_top_eq_opensRange]; rfl
  have hle : χ.c ''ᵁ ⊤ ≤ ρ ⁻¹ᵁ UB := fun w hw => hsub (himg ▸ hw)
  have hx0 : x0 ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := by
    show (ρ ⁻¹ᵁ UB).ι.base x0 ∈ ((χ.c ''ᵁ ⊤ : X.V.Opens) : Set X.V)
    rw [himg]; exact hzr
  have hgen : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) :=
    ((genericPoint_spec (ρ ⁻¹ᵁ UB : Scheme.{u})).mem_open_set_iff (TopologicalSpace.Opens.isOpen _)).mpr ⟨x0, trivial, hx0⟩
  refine ⟨χ, L, γ, hoi, hle, hgen, ⟨hd1, hd2, hft, hα, hpi, hTm, fun l hl => ?_, hcol⟩, ⟨?_, fun _ => ⟨Finset.univ.biUnion L, ?_, ?_⟩⟩, ?_⟩
  · have h1 := χ.C.α_pos l hl
    rw [hα l] at h1
    rcases Nat.eq_zero_or_pos (γ l) with h | h
    · rw [h, mul_zero] at h1; omega
    · exact h
  · rw [Scheme.IdealSheafData.comap_id]; exact hpi
  · intro l hl
    simp only [Finset.mem_biUnion] at hl
    obtain ⟨n, -, hn⟩ := hl
    exact (hcol n).1 hn
  · simp only [Scheme.IdealSheafData.comap_id]
    rw [← X.crs.2.2.2.2.2.2.2.2.2.1, Set.preimage_iUnion, Finset.set_biUnion_biUnion]
    simp only [Finset.mem_univ, Set.iUnion_true]
    exact Set.iUnion_congr fun n => (hcol n).2
  · intro x
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.model_germ_generic_mem MV _ x0 hx0 hgen _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_chart_lift_of_centered_point (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartLiftOfCenteredPoint.{u} p := by
  intro sB Bs s X ρ hO _hCl UB _ _ Kf _ _ _ MB MV B hK R hR χ L γ hoi hsub hgen hstr hgR O _ _ _ Vp _ hAC hSF P hP hc
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart MV χ hgen P := fun s => ⟨hc.1 (hgR s), (hc.2 _ (hgR s)).1⟩
  have hLoc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldIsValued_of_untiltNormIsValuation Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.ξ P.dist
  have hDom : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) := hCy.2.1
  have hπ := hstr.2.2.2.2.1
  set m : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hm
  have hP' : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F MV.pointSpace := ⟨hP.1, hP.2.1, ⟨R, hR, hc⟩, hP.2.2.2⟩
  have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI ∈ X.π.support :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.mem_support_of_mem_tube hO hK ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩ hP' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.is_centre_of_centrePoint hsub hI)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m) < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.norm_lt_one_of_centrePoint_mem_support hI X.π m hπ hz
  obtain ⟨-, hC, hFX, hFπ, -, -⟩ := hK
  obtain ⟨xP, hxP⟩ : P.R ∈ MB.pointSpace := by rw [← hFX]; exact hP.1
  have hReq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRing_eq_at_integralPoint MB (ρ ∣_ UB) hC xP hxP.symm hsub hI
  have h1 : (1 : Kf) ∈ MB.idealOfSheaf (Bs.X.π.comap UB.ι) (MB.point xP) := by
    rw [hxP, ← hFπ]; exact hP.2.1
  have hxs := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.not_mem_support_of_one_mem_idealOfSheaf MB _ _ h1
  set y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)
  have hy : UB.ι.base ((ρ ∣_ UB).base y) = ρ.base ((ρ ⁻¹ᵁ UB).ι.base y) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hz2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (ξ := P.ξ)) ∉ X.π.support := by
    intro h
    apply hxs
    rw [← hReq.1]
    have h' : (ρ ⁻¹ᵁ UB).ι.base y ∈ X.π.support := h
    rw [hO.2.1] at h'
    rw [Scheme.IdealSheafData.support_comap] at h' ⊢
    have h'' : ρ.base ((ρ ⁻¹ᵁ UB).ι.base y) ∈ Bs.X.π.support := h'
    show UB.ι.base ((ρ ∣_ UB).base y) ∈ Bs.X.π.support
    rw [hy]; exact h''
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ne_zero_of_not_mem_support hI X.π m hπ hz2
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m) := by
    refine pos_iff_ne_zero.2 fun h0 => hne ?_
    have e1 := hCy.2.2.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m)
    rw [h0] at e1
    exact (IsFractionRing.injective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)) ((hCy.2.2.2.2.1 _).1 e1 |>.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m)
  have hua : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m) := by rw [← ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm Vp P.ξ P.dist]
  obtain ⟨j, hj, hspan, hjη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift.{u} p X.V χ O Vp hAC hSF P.ξ P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI)
    ⟨a, ha.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom_mk hI m).symm, hua ▸ hpos, hua ▸ hlt⟩
  refine ⟨j, hj, hspan, ?_⟩
  have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hspan = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI := by
    apply Ideal.Quotient.ringHom_ext
    ext s
    exact hjη s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χ j hspan, hq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint_realizes MB (ρ ∣_ UB) hC xP hxP.symm hsub hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_preserves_monomial_values_of_charts {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsStrictChartAtCenter.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialsFactorThroughChartCoordinates.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartLiftOfCenteredPoint.{u} p)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveGivesChartMoveSameChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesMonomialValues.{u} p := by
  intro sB Bs s X ρ hOv hCl UB _ _ Kf _ _ _ MB MV B hPk O _ _ _ Vp _ hac hf1 hEq P hP Q hQ R hR hsg m hm
  obtain ⟨χ, L, γ, hoi, hsub, hgen, hSL, hS1, hφR⟩ :=
    hC sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 R hR P hP hsg.1
  have := hoi
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen with hφ
  have hmono := hF sB Bs s X ρ hOv hCl UB Kf MB MV B hPk R hR χ L γ hoi hsub hgen hSL hφR
  have hcomp := fun (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) j (hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField_realizes MV χ hsub hgen P j hr
  obtain ⟨jP, hjP, hrP⟩ := hL sB Bs s X ρ hOv hCl UB Kf MB MV B hPk R hR χ L γ hoi hsub hgen hSL hφR O Vp hac hf1 P hQ.1 hsg.1
  obtain ⟨jQ, hjQ, hrQ⟩ :=
    hL sB Bs s X ρ hOv hCl UB Kf MB MV B hPk R hR χ L γ hoi hsub hgen hSL hφR O Vp hac hf1 Q hQ.2.1 hsg.2.1
  have hOM := hM sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 χ L γ hSL jP jQ hjP hjQ P Q hrP hrQ hP hQ
  obtain ⟨w, -, -, hw⟩ := hEq O Vp hac hf1 χ L γ hSL χ L γ hSL jP jQ hjP hjQ hOM
  have hsc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.sameCenter_of_sameGeometricCenter Vp hsg φ hφR jP jQ (hcomp P jP hrP) (hcomp Q jQ hrQ)
  have hl := hw χ hS1 jP jQ hjP hjQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.imagePoint_id χ jP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.imagePoint_id χ jQ) hsc
  have hvP : ∀ x, P.seminorm (φ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jP (χ.C.equation p)) (jP x) := fun x => by
    obtain ⟨h, e⟩ := hcomp P jP hrP x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_quotientNorm Vp P _ h _ e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.quotientNorm_congr Vp hrP.fst.symm]
  have hvQ : ∀ x, Q.seminorm (φ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (χ.C.equation p)) (jQ x) := fun x => by
    obtain ⟨h, e⟩ := hcomp Q jQ hrQ x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_quotientNorm Vp Q _ h _ e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.quotientNorm_congr Vp hrQ.fst.symm]
  obtain ⟨u, a, hu, ha, rfl⟩ := hmono m hm
  have hRP : R ≤ P.R := hsg.1.1
  have hRQ : R ≤ Q.R := hsg.2.1.1
  have hpr : ∀ i, φ (χ.C.coord i) ^ a i ∈ R := fun i => R.pow_mem (hφR _) _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_mul Vp Q (hRQ hu.1) (Q.R.prod_mem fun i _ => hRQ (hpr i)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_mul Vp P (hRP hu.1) (P.R.prod_mem fun i _ => hRP (hpr i)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_one_of_isUnitIn Vp Q hsg.2.1 hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_one_of_isUnitIn Vp P hsg.1 hu,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_prod Vp Q _ _ fun i => hRQ (hpr i), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_prod Vp P _ _ fun i => hRP (hpr i)]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_pow Vp Q (hRQ (hφR _)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_pow Vp P (hRP (hφR _))]
  by_cases hx : l ∈ χ.C.xs
  · rw [hvP, hvQ, hl l hx]
  · rw [ha l hx, pow_zero, pow_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
