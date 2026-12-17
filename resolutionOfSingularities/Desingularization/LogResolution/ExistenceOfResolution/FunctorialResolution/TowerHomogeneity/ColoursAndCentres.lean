import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.HomogeneousIdealStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialTowerModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialVariety
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.OpenRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TransferToModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerCartierComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.FlatOfRegularStrict
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.GradingHomOfComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousMapsAndComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerHomogeneityCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HomogeneityOfCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.CoactionExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.HomogeneousCoactionChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.SeparatednessAndReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradedMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.ColoursAndCentres
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.comap_isHomogeneous_of_mono (n : ℕ) {Y V S : Scheme.{u}} (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hgY : gY.IsGradedCover) (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (hgS : gS.IsGradedCover)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction V) (hc : c.IsAdmissible) (a : V ⟶ S) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS c.toGrading a) (e : Y ⟶ V)
    (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gY (e ≫ a)) (hred : IsReduced Y) (hp : ∀ y : Y, ((n : ℕ) : Y.presheaf.stalk y) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ V), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    (K : V.IdealSheafData) (hK : c.IsHomogeneousIdeal K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal gY (K.comap e) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_comap (c.toGrading_isAdmissible hc) hgY
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.grading_hom_of_comp n V Y S c.toGrading gY gS e a (c.toGrading_isAdmissible hc) hgY hgS ha hea hred hp hmono)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isHomogeneousIdeal_of_isHomog c hc K hK)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.tower_homogeneous_of_colours_and_centres {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColoursAreHomogeneous.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerCentresAreHomogeneous.{u} p) (hK12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsValid.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerIdealsHomogeneous.{u} p := by
  intro Tr κ δ E X hF
  obtain ⟨hTr, hE, ⟨hD, -⟩, -⟩ := hF
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := id hD
  have hD0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E X.D := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hAd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E := ⟨X.D.Er, X.D.q, X.D.t, h1, h2, h3, h4, X.D.U, h5⟩
  have hRH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E X.D.Er X.D.q X.D.t X.D.U := ⟨hTr, hE, h1, h2, h3, h4, h5⟩
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ X.D.Er X.D.U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run hTr h2 h3 h5
  obtain ⟨-, -, -, he0, -, hπ0, -, hX0r, hX0n, hT1, hιo, hιD, -, -, hT2, -⟩ := hb
  obtain ⟨hred, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isReduced_and_char_ne_zero_of_flat hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.fiber_flat_of_regular_strict p hRS) hTr hE hAd X.D hD0
  have hGD := hG E X.D.Er X.D.q X.D.t h1
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q) X.D.gY (X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase) := by
    rw [← h7]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isGradedHom_comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneous_neighborhoods _ _ _ hGD h8 h9 _ _ h10 h11
  obtain ⟨c0, hc0, hc0u, hc0w, hc0I⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_on_initial_of_torus _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torus_coaction_exists Tr κ E X.D.Er X.D.q X.D.t X.D.U hRH
  have hroom0 : ∃ n : ℕ, (∀ x : X.D.U.X0.V, ringKrullDim (X.D.U.X0.V.presheaf.stalk x) ≤ n) ∧
      2 * (n + 1) + 1 ≤ X.D.U.X0.r0 :=
    ⟨κ.nmax, fun x => hX0n ▸ X.D.U.X0.dim_le x, hX0r ▸ h2.2.1⟩
  obtain ⟨cs1, -, hg1, -, hk1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.exists_homogeneous_coaction_chain hC hK Tr hTr X.D.Er X.D.q 1 X.D.U.X0 X.D.U.e0 c0 hc0 hc0u hc0w hroom0 _ hc0I
    κ.L κ.Θ1 κ.D1 X.D.U.T1 X.D.U.J1 X.D.U.K1 hT1
  obtain ⟨hcW, hcWu, hcWw⟩ := hg1 κ.L le_rfl
  obtain ⟨cV, hcV, hcVu, hcVw, hcVI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_transfers_of_restrict_stable_homogeneous _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_restricts_to_open_subscheme _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_cover_stable hK12 Tr κ E X.D.Er X.D.q X.D.t X.D.U hRH
    (cs1 κ.L) hcW hcWu hcWw
  obtain ⟨hrL, hnL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.tower_invariants_const hT1 κ.L le_rfl
  have hroom1 : ∃ n : ℕ, (∀ x : X.D.U.firstOpen.V, ringKrullDim (X.D.U.firstOpen.V.presheaf.stalk x) ≤ n) ∧
      2 * (n + 1) + 1 ≤ X.D.U.firstOpen.r0 := by
    refine ⟨κ.nmax, fun x => ?_, ?_⟩
    · have := hιo
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.ringKrullDim_stalk_of_isOpenImmersion X.D.U.ι x, ← hX0n, ← hnL]
      exact (X.D.U.T1.level κ.L).2.dim_le _
    · rw [hιD.2.2.1, hrL, hX0r]; exact h2.2.1
  obtain ⟨cs2, -, hg2, -, hk2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.exists_homogeneous_coaction_chain hC hK Tr hTr X.D.Er X.D.q _ X.D.U.firstOpen X.D.U.firstOpenToBase cV hcV hcVu hcVw hroom1
    X.D.U.I2 hcVI κ.L' κ.Θ2 κ.D2 X.D.U.T2 X.D.U.J2 X.D.U.K2 hT2
  have := he0
  have := hιo
  have hO1 : ∀ j ≤ κ.L, IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (X.D.U.T1.level j).2.π).ι ≫ X.D.U.T1.toBase j ≫ X.D.U.e0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement hTr hT1 X.D.U.e0 (by infer_instance)
  have hOL := hO1 κ.L le_rfl
  have hOV : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X.D.U.firstOpen.π).ι ≫ X.D.U.ι ≫ X.D.U.T1.toBase κ.L ≫ X.D.U.e0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_comp_of_preimage X.D.U.ι _ _ _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement, ← hιD.1.2.1])
  have hO2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement hTr hT2 (X.D.U.ι ≫ X.D.U.T1.toBase κ.L ≫ X.D.U.e0) hOV
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hj : (j : ℕ) ≤ κ.L := j.2.le
    obtain ⟨hcj, hcju, -⟩ := hg1 j hj
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.tower_map_isSeparated hTr hT1 j hj
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.comap_isHomogeneous_of_mono p X.D.gY h9 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q) hGD (cs1 j) hcj (X.D.U.T1.toBase j ≫ X.D.U.e0)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.isGradingHom_of_isWeightedOver _ _ _ _ hcju) _ ?_ hred hp ?_ _ (hk1 j j.2)
    · have e : (X.D.U.Ifff.subschemeι ≫ X.D.U.T2.toBase κ.L' ≫ X.D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap X.D.U.T1 κ.L j hj) ≫
          X.D.U.T1.toBase j ≫ X.D.U.e0 = X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase := by
        simp only [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
        rw [reassoc_of% (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_comp_projection X.D.U.T1 j κ.L hj)]
      rw [e]; exact hA
    · refine fun Z b1 b2 hZ hpZ hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.eq_of_comp_eq_of_reduced X.D.Er _ (X.D.U.T1.level j).2.π ?_ (hO1 j hj) Z b1 b2 hZ hpZ hb
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 j hj, hπ0]
      simp only [← Scheme.IdealSheafData.comap_comp]
  · have hj : (j : ℕ) ≤ κ.L' := j.2.le
    obtain ⟨hcj, hcju, -⟩ := hg2 j hj
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.tower_map_isSeparated hTr hT2 j hj
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.tower_map_isSeparated hTr hT1 κ.L le_rfl
    have hsep : IsSeparated (X.D.U.T2.toBase j ≫ X.D.U.firstOpenToBase) := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]; infer_instance
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.comap_isHomogeneous_of_mono p X.D.gY h9 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q) hGD (cs2 j) hcj (X.D.U.T2.toBase j ≫ X.D.U.firstOpenToBase)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.isGradingHom_of_isWeightedOver _ _ _ _ hcju) _ ?_ hred hp ?_ _ (hk2 j j.2)
    · have e : (X.D.U.Ifff.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap X.D.U.T2 κ.L' j hj) ≫ X.D.U.T2.toBase j ≫ X.D.U.firstOpenToBase =
          X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase := by
        simp only [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase]
        rw [reassoc_of% (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_comp_projection X.D.U.T2 j κ.L' hj)]
      rw [e]; exact hA
    · refine fun Z b1 b2 hZ hpZ hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.eq_of_comp_eq_of_reduced X.D.Er _ (X.D.U.T2.level j).2.π ?_ (hO2 j hj) Z b1 b2 hZ hpZ hb
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 j hj, hιD.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ0]
      simp only [← Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.ColoursAndCentres
