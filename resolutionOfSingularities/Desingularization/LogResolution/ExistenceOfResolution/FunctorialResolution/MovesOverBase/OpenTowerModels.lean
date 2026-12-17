import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.GoodPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.TrivialGradingInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.BlowupHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.OpenTowerModels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.model_points_are_good_of_snc {p : ℕ} [Fact p.Prime]
    (hS : @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isNoetherianRing_intLocalizationAtPrime p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelPointsAreGood.{u} p := by
  intro sB Bs s X ρ hOv _hCl UB _ _ Kf _ _ _ MB MV B hPk R hR
  obtain ⟨x, rfl⟩ := hR
  obtain ⟨-, hC, hX, hπ, -⟩ := hPk
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback B.F.X B.F.π) (MV.point x)
  rw [hX, hπ]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.good_pullback_at_point hS X (ρ ⁻¹ᵁ UB) MB MV (ρ ∣_ UB) hC _ ?_ x
  rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, ← hOv.2.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_open_tower_model_of_open_normalized_blowup (p : ℕ) [Fact p.Prime] (hNO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsOpenTowerModel.{u} p := by
  intro sB Bs s X ρ hO _hCl UB _ _ Kf _ _ _ MB MV B hpk
  obtain ⟨hcl, hcBV, hX, hπ, hBN, hBp⟩ := hpk
  obtain ⟨-, -, -, -, hregB, -, hndB, -⟩ := Bs.X.crs
  obtain ⟨-, -, -, JJ, Wm, m, ι, hNm, hJJ, hιo, hιm⟩ := hO
  have hFX : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X = MB.pointSpace := hX
  have hFπ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hπ
  have hpullF : ∀ R ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π R = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π R := fun R hR =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.idealSheafProperties (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)).pull_self (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.var (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.idl hR
  have hvarB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace := hFX ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.var
  have hicB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_modelPoint hregB UB MB
  have hJne : JJ.comap UB.ι ≠ ⊥ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.comap_ne_bot_of_isNowhereDense JJ hndB hJJ UB
  have hidlJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing _ Kf _ MB _ hJne hvarB
  have hopV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace MV.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι))) :=
    hNO Bs.X.V JJ Wm m hNm X.V ι ρ hιm UB Kf MB MV hcBV hicB hJne
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι)), ⟨MB.idealOfSheaf (JJ.comap UB.ι), ⟨hFX ▸ hidlJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantIdeal_of_trivialGrading _ (hFX ▸ hidlJ), ?_⟩,
    by rw [hFX]⟩, hopV⟩
  intro R hR
  rw [hpullF R hR, hFπ]
  rw [hFX] at hR
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.cosupportedIn_of_support_subset MB ?_ R hR
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  exact fun y hy => hJJ hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.shared_center_is_geometric_of_open_model {p : ℕ} [Fact p.Prime] (hMod : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsOpenTowerModel.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovedPointsShareCenter.{u} p)
    (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.SharedCenterIsGeometric.{u} p := by
  intro sB Bs s X ρ hOv hCl UB _ _ Kf _ _ _ MB MV B hPk O _ _ _ Vp _ hac hf1 hEq P hP Q hQ R hR hcP hcQ
  obtain ⟨W₁, ⟨J, hJ, rfl⟩, hOp⟩ := hMod sB Bs s X ρ hOv hCl UB Kf MB MV B hPk
  have hpB : B.F.p = p := hPk.2.2.2.2.2
  have hBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some Bs.N) := ⟨Bs.one_le_N, B.snc⟩
  have hWv := (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.normalizedBlowupIsVariety_intLocalizationAtPrime p Kf _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X J
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.var (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.inv hJ.1 hJ.2.1).1
  have hall : ∀ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove (some Bs.N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B) P Q' true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' R := by
    intro Q' hQ'
    obtain ⟨R', hR', hcP', hcQ'⟩ := hC sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 hEq P hP Q' hQ'
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.isCenter_unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hWv P (hOp.1 hR) (hOp.1 hR') hcP hcP'
    exact e ▸ hcQ'
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.norm_invariant_under_all_centre_moves (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) hMP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.moveCentre_localizationInt p)
    ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ Kf Kf p O Vp hac (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) B.F
    (some Bs.N) 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B) hpB hBase J P R hJ hQ.1 (hOp.1 hR) hcP hall Q hQ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_equivariant_on_model_of_geometric_center {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelPointsAreGood.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovedPointsShareCenter.{u} p) (hGeo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.SharedCenterIsGeometric.{u} p)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesMonomialValues.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerEquivariantOnModel.{u} p := by
  intro sB Bs s X ρ hOv hCl UB _ _ Kf _ _ _ MB MV B hPk O _ _ _ Vp _ hac hf1 hEq
  refine ⟨hG sB Bs s X ρ hOv hCl UB Kf MB MV B hPk, fun P hP Q hQ => ?_⟩
  obtain ⟨R, hR, hcP, hcQ⟩ := hC sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 hEq P hP Q hQ
  have hsg := hGeo sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 hEq P hP Q hQ R hR hcP hcQ
  exact ⟨R, hR, hsg, hM sB Bs s X ρ hOv hCl UB Kf MB MV B hPk O Vp hac hf1 hEq P hP Q hQ R hR hsg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_equivariant_on_model_of_open_model {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelPointsAreGood.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovedPointsShareCenter.{u} p) (hMod : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsOpenTowerModel.{u} p)
    (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesMonomialValues.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerEquivariantOnModel.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_equivariant_on_model_of_geometric_center hG hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.shared_center_is_geometric_of_open_model hMod hC hMP) hM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.OpenTowerModels
