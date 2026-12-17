import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.InverseIdealsAndWeightZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.NonzeroComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ideal_of_model_is_ideal_sheaf (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IdealOfModelIsIdealSheaf.{u} p := by
  intro sB Bs s X ρ hO _hCl K W ν hN UB _ _ _ Kf _ _ _ MB MV MW B hP hT
  have hnd : IsNowhereDense (X.π.support : Set X.V) := X.crs.2.2.2.2.2.2.1
  have hne := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.comap_ne_bot_of_support_subset_nowhereDense X.π K hnd hT.1.2.1 (ρ ⁻¹ᵁ UB)
  have hic : ∀ x, IsIntegrallyClosed (MV.point x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x.1) := X.crs.2.2.2.2.1 _
    have h1 := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing (X.V.presheaf.stalk x.1)
    have h2 : IsIntegrallyClosed ((ρ ⁻¹ᵁ UB).toScheme.presheaf.stalk x) :=
      IsIntegrallyClosed.of_equiv (Scheme.Opens.stalkIso (ρ ⁻¹ᵁ UB) x).commRingCatIsoToRingEquiv.symm
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isIntegrallyClosed_stalk_iff_point MV x).1 h2
  have hvar : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MV.pointSpace := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.isNormalVarietyOfIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf _ MV hic
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime.{u} p
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf _ MV _ hne hvar

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ideal_cosupported_in_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IdealCosupportedInPullback.{u} p := by
  intro sB Bs s X ρ hO _hCl K W ν hN UB _ _ _ Kf _ _ _ MB MV MW B hP hT
  obtain ⟨⟨-, hCB, hX, hπ, -, -⟩, -⟩ := hP
  show ∀ R ∈ MV.pointSpace, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback B.F.X B.F.π R ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.modelIdeal MV K R)
  rw [hX, hπ]
  rintro _ ⟨x, rfl⟩
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.dominates_of_isFunctionFieldCompatible MB MV (ρ ∣_ UB) hCB x
  obtain ⟨V, hV, U, hw, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.exists_affineOpens_le_preimage (ρ ∣_ UB) x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.pullback_idealOfSheaf_eq_spanIn MB MV (ρ ∣_ UB) x hd _ V hV]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.spanIn_subset_rad
  rintro _ ⟨a, ha, rfl⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.stalkToField_germ_appLE MB MV (ρ ∣_ UB) hCB x V hV U hw e a]
  have hsupp : ∀ ⦃y⦄, y ∈ (K.comap (ρ ⁻¹ᵁ UB).ι).support → y ∈ (X.π.comap (ρ ⁻¹ᵁ UB).ι).support := by
    intro y hy
    rw [Scheme.IdealSheafData.support_comap] at hy ⊢
    exact hT.1.2.1 hy
  have hcos := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.idealSheaf_correspondence_intLocalizationAtPrime p).2.2.1 Kf _ MV (K.comap (ρ ⁻¹ᵁ UB).ι) _ hsupp
  apply hcos _ ⟨x, rfl⟩
  have h1 := _root_.AlgebraicGeometry.Scheme.IdealSheafData.appLE_mem_comap_ideal (Bs.X.π.comap UB.ι) (ρ ∣_ UB) V U e ha
  have h2 : (Bs.X.π.comap UB.ι).comap (ρ ∣_ UB) = X.π.comap (ρ ⁻¹ᵁ UB).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, ← hO.2.1]
  rw [h2] at h1
  have h3 : X.π.comap (ρ ⁻¹ᵁ UB).ι ≤
      Scheme.IdealSheafData.vanishingIdeal (X.π.comap (ρ ⁻¹ᵁ UB).ι).support := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support]; exact Scheme.IdealSheafData.le_radical _
  have h4 := (Scheme.IdealSheafData.le_def.mp h3) U h1
  refine ⟨x, rfl, Submodule.subset_span ?_⟩
  exact Set.mem_iUnion.2 ⟨U, Set.mem_iUnion.2 ⟨hw, ⟨_, h4, rfl⟩⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_stable_under_ideal_of_cosupport_and_moves (p : ℕ) [Fact p.Prime] (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IdealOfModelIsIdealSheaf.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IdealCosupportedInPullback.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesRealizedByCharts.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStableUnderIdeal.{u} p := by
  intro sB Bs s X ρ hO hCl K W ν hN UB _ _ _ Kf _ _ _ MB MV MW B hP O _ _ _ Vp _ hAC hSF hT
  have hIdl := hI sB Bs s X ρ hO hCl K W ν hN UB Kf MB MV MW B hP hT
  refine ⟨hIdl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.invIdl_of_isCoherentIdeal _ hIdl, hC sB Bs s X ρ hO hCl K W ν hN UB Kf MB MV MW B hP hT, ?_⟩
  intro P hPt Q hQ
  obtain ⟨χ, L, γ, χ', L', γ', j, j', hs, hs', hc, hc', hm, h1, h2⟩ :=
    hR sB Bs s X ρ hO hCl K W ν hN UB Kf MB MV MW B hP O Vp hAC hSF P hPt Q hQ
  rw [h1, h2]
  exact (hT.2 O Vp hAC hSF χ L γ hs χ' L' γ' hs' j j' hc hc' hm).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_stable_under_ideal_of_moves_realized (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesRealizedByCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStableUnderIdeal.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_stable_under_ideal_of_cosupport_and_moves p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ideal_of_model_is_ideal_sheaf p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ideal_cosupported_in_pullback p) hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.point_transfer_to_charts_of_ball_and_composed_moves (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsRealizingUntiltPoint.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMovePreservesClopen.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBall.{u} p)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.EqualMonomialValuesGiveChartConclusion.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PointTransferToCharts.{u} p := by
  intro sB Bs s X ρ hOver hCl K W ν hN hKs hCRS UB _ _ _ Kf _ _ _ MB MV MW B hPkg O _ _ _ Vp _ hAC hSF χ L γ hχ χ' L' γ' hχ'
    j j' hj hj' hM hz
  have hclo : IsClopen (UB : Set Bs.X.V) := hPkg.1.1
  obtain ⟨P, hP, hPW, hPB⟩ :=
    hA sB Bs s X ρ hOver hCl K W ν hN hKs hCRS UB Kf MB MV MW B hPkg O Vp hAC hSF χ L γ hχ j hj hz
  have hz' := hB sB Bs s X ρ UB hclo O Vp hAC hSF χ χ' j j' hj hj' hM hz
  obtain ⟨Q, hQ, -, hQB⟩ :=
    hA sB Bs s X ρ hOver hCl K W ν hN hKs hCRS UB Kf MB MV MW B hPkg O Vp hAC hSF χ' L' γ' hχ' j' hj' hz'
  refine ⟨P, Q, hPW, ⟨hPB, hQB, ?_, fun i => i.elim0⟩, ?_⟩
  · exact hC sB Bs s X ρ hOver hCl K W ν hN hCRS UB Kf MB MV MW B hPkg O Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj'
      hM hz P Q hP hQ hPB hQB
  · exact hD sB Bs s X ρ hOver hCl K W ν hN hCRS UB Kf MB MV MW B hPkg O Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj'
      hM hz P Q hP hQ hPW

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.point_transfer_to_charts_of_ball (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsRealizingUntiltPoint.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBall.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.EqualMonomialValuesGiveChartConclusion.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PointTransferToCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.point_transfer_to_charts_of_ball_and_composed_moves p hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.chartMovePreservesClopen p) hC hD

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStability
