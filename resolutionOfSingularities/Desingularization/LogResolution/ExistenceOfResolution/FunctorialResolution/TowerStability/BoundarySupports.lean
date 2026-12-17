import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartPointsOnOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ClosedPointRange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.EquivariantRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeAsEqualityLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveStableStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.BoundarySupports
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.isEffectiveCartier_boundary {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor X.π := by
  intro x
  obtain ⟨W, f, hxW, hfW, hTW⟩ := X.Tm_inv x
  refine ⟨W, f ^ X.r0, hxW, pow_mem hfW _, ?_⟩
  rw [← X.Tm_pow W, hTW, Ideal.span_singleton_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.support_comap_subset {X Y : Scheme.{u}} (f : X ⟶ Y) {I π : Y.IdealSheafData}
    (h : (I.support : Set Y) ⊆ π.support) : ((I.comap f).support : Set X) ⊆ (π.comap f).support := by
  intro x hx
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage] at hx ⊢
  exact h hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.support_subset_of_mul {X : Scheme.{u}} {Ka Kb I2 π : X.IdealSheafData}
    (hI : ∀ W : X.affineOpens, I2.ideal W = Ka.ideal W * Kb.ideal W)
    (ha : (Ka.support : Set X) ⊆ π.support) (hb : (Kb.support : Set X) ⊆ π.support) :
    (I2.support : Set X) ⊆ π.support := by
  intro x hx
  by_contra hxπ
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h2 := (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I2) (U := ⟨W, hW⟩) hxW).mp hx
  have nA : ¬ x ∈ X.zeroLocus (U := W) (Ka.ideal ⟨W, hW⟩ : Set Γ(X, W)) := fun h =>
    hxπ (ha ((Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := Ka) (U := ⟨W, hW⟩) hxW).mpr h))
  have nB : ¬ x ∈ X.zeroLocus (U := W) (Kb.ideal ⟨W, hW⟩ : Set Γ(X, W)) := fun h =>
    hxπ (hb ((Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := Kb) (U := ⟨W, hW⟩) hxW).mpr h))
  rw [Scheme.mem_zeroLocus_iff] at h2 nA nB
  push_neg at nA nB
  obtain ⟨a, haI, hxa⟩ := nA
  obtain ⟨b, hbI, hxb⟩ := nB
  have hab : a * b ∈ I2.ideal ⟨W, hW⟩ := by
    rw [hI]
    exact Ideal.mul_mem_mul haI hbI
  exact h2 _ hab (by rw [Scheme.basicOpen_mul]; exact ⟨hxa, hxb⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.firstTower_end_over_base (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants)
    (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hRu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hκ : κ.IsAdmissible) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U)
    (hN : 1 ≤ κ.N) (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) (U.T1.level κ.L).2 (U.T1.toBase κ.L))
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) (U.T1.level κ.L).2 (U.T1.toBase κ.L))
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) (U.T1.level κ.L).2 (U.T1.toBase κ.L) (𝟙 (U.T1.level κ.L).2.V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) U.firstOpen (U.ι ≫ U.T1.toBase κ.L) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) U.firstOpen (U.ι ≫ U.T1.toBase κ.L) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (⟨U.X0, κ.N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) U.firstOpen (U.ι ≫ U.T1.toBase κ.L) (𝟙 U.firstOpen.V) := by
  obtain ⟨-, -, hπ0, -, hX0r, -, hT1, hoi, hMD, hrange, -⟩ := hU
  have := hoi
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeIsEqualityLocus U := hrange
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) := by
    have h := hInv Tr hRu 1 U.X0 ((Er.idealSupParamPow κ.N).comap U.e0) (κ.N - 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_ideal U hπ0) κ.L κ.Θ1 κ.D1
      U.T1 U.J1 U.K1 hT1 (by rw [hX0r]; exact hκ.2.2.2.1)
    rw [← Scheme.IdealSheafData.comap_comp] at h
    exact h
  have hπW : (U.T1.level κ.L).2.π =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_firstTowerMap, ← hπ0]
    exact hO.2.1
  have hπV1' : U.firstOpen.π = (U.T1.level κ.L).2.π.comap U.ι := hMD.1.2.1
  have hπV1 : U.firstOpen.π = U.X0.π.comap (U.ι ≫ U.T1.toBase κ.L) := by
    rw [hπV1', Scheme.IdealSheafData.comap_comp, hO.2.1]
  refine ⟨?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.equivariant_restrict_open U.ι hMD hE⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.over_base_restrict_open hO U.ι hMD fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.mem_range_of_not_mem_boundary U hR hEC x ?_
    rw [← hπW, hO.2.1, Scheme.IdealSheafData.support_comap]
    exact hx
  · intro O _ _ _ Vp hAC hSF χ L γ hχ j hj χB LB γB jB jB' hB hoB hjB hjB' hP hSCB hd
    obtain ⟨χ', L', γ', j', hχ', hj', hQ⟩ := hC O Vp hAC hSF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ U.ι) L γ
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrictLayered_chartCompOpen hMD hχ) j hj χB LB γB jB jB' hB hoB hjB hjB'
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff _ _ _ _ _ _).1 hP) hSCB
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_chartCompOpen, ← hπV1']; exact hd)
    have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.image_points_eq_of_move U hR hπ0 hN hπV1 Vp hAC χ j hj χ' j' χB LB γB hB hoB jB jB' hjB hjB'
      hP hQ hSCB hd
    have : IsLocalRing (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
    have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.closedPoint_mem_range U hR hEC hπW Vp χ' hχ' j' hj' heq (IsLocalRing.closedPoint _)
      (fun y => IsLocalRing.specializes_closedPoint y)
    have hr : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base ⊆ Set.range U.ι.base := by
      rintro _ ⟨y, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').continuous).mem_open
        U.ι.isOpenEmbedding.isOpen_range hz
    obtain ⟨χV, LV, γV, jV, hχV, -, hjV, hI⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.exists_chart_point_on_open hSC _ U.firstOpen U.ι hπV1' Vp hAC hSF χ' L' γ' hχ' j' hj' hr
    exact ⟨χV, LV, γV, jV, hχV, hjV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp hI hQ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.BoundarySupports
