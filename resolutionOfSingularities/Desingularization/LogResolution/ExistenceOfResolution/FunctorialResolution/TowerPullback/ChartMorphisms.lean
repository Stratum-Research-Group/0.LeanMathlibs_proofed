import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallsTubesAndWindowUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PushForwardOfNearbyPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallSurjectivityCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SurjectivityOfBallPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PullbackTowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.ChartMorphisms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.supOnBallsIdeal_pullback (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward.{u} p)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ChartPointHasImageOfWindowDataHom.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p := by
  intro s X X' f hf I D J hJ
  have hf' := hf
  obtain ⟨⟨hsm, hπ, hB⟩, hT, hr, hstr⟩ := hf'
  obtain ⟨hicl, hsupp, hball⟩ := hJ
  have : Smooth f := hsm
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth f J hicl, ?_, ?_⟩
  · rw [hπ, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun x hx => hsupp hx
  intro O _ _ _ Vp hAC hSF χ' L' γ' hχ' j hj
  obtain ⟨χ, L, γ, hχ, i, hi, hrad, hIm, honto⟩ := hO s X X' f hf O Vp hAC hSF χ' L' γ' hχ' j hj
  have hK : ∀ K : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j (K.comap f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ i K := fun K =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f K χ' j χ i hIm
  have hJi := hball O Vp hAC hSF χ L γ hχ i hi
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j (J.comap f) = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ' γ' j (I.comap f)) ^ D
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ i J = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ γ i I) ^ D at hJi
  rw [hK J, hJi]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  congr 1
  apply le_antisymm
  · refine csSup_le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.bddAbove_ballNorms Vp χ' γ' j _) ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.mem_ballNorms_self Vp χ γ i hi I⟩ ?_
    rintro r ⟨i'', hi'', hsc, hd, rfl⟩
    obtain ⟨j'', hj'', hsc', hd', hIm''⟩ := honto i'' hi'' hsc hd
    exact ⟨j'', hj'', hsc', hd', (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f I χ' j'' χ i'' hIm'').symm⟩
  · refine csSup_le ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.mem_ballNorms_self Vp χ' γ' j hj _⟩ ?_
    rintro r ⟨j'', hj'', hsc, hd, rfl⟩
    have hlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j j'' : ℝ) < 1 :=
      lt_of_le_of_lt hd (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltNorm_monomial_lt_one Vp hχ' hj)
    obtain ⟨χ1, L1, γ1, hχ1, i1, i1', hi1, hi1', hsc1, hdle1, hrad1, hJ1⟩ :=
      hP s X X' f hf O Vp hAC hSF χ' L' γ' hχ' j j'' hj hj'' hsc hlt
    have h1 := hball O Vp hAC hSF χ1 L1 γ1 hχ1 i1 hi1
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ1 i1 J = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ1 γ1 i1 I) ^ D at h1
    have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j'' (I.comap f) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ1 γ1 i1 I := by
      refine ⟨i1', hi1', hsc1, ?_, (hJ1 I).2⟩
      rw [hrad1]
      exact le_trans (NNReal.coe_le_coe.2 hdle1) hd
    have heq : sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ1 γ1 i1 I) = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ γ i I) := by
      refine (pow_left_inj₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sSup_ballNorms_nonneg Vp _ _ _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sSup_ballNorms_nonneg Vp _ _ _ _) hD.ne').1 ?_
      rw [← h1, ← hJi, ← (hJ1 J).1, hK J]
    rw [← heq]
    exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.bddAbove_ballNorms Vp χ1 γ1 i1 I) hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.tower_pullback_of_ballPointPullback (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward.{u} p)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ChartPointHasImageOfWindowDataHom.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerBaseChangeExistsUnique_of_supOnBalls p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.supOnBallsIdeal_pullback p hP hO) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.supBallIdealUnique p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.tower_pullback_of_chartMorphism (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p)
    (hCO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointsLiftAlongSmooth.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.tower_pullback_of_ballPointPullback p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nearby_chart_points_push_forward_of_chart_hom p hCM hBT) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_pullback_surjective_of_chart_lift p hCO)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.ChartMorphisms
