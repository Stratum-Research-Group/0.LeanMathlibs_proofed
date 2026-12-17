import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SecondHalf
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.StageBoundary
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.TowerStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.OpenWindowData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRuns
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.second_half_pullback_strict (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u}) (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationCommutesWithFlatPullback.{u})
    {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr)
    {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') (hr : Er'.r0 = Er.r0)
    (hc : Er'.c = Er.c ∨ Er'.I = ⊤) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (hN : 2 ≤ κ.N) (hh : κ.h + 3 ≤ κ.N)
    (P Q : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (gL : Q.2.V ⟶ P.2.V) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsWindowDataHomSigma P Q gL) (ρY : P.2.V ⟶ Er.EE) (ρY' : Q.2.V ⟶ Er'.EE)
    (hρ : ρY' ≫ f' = gL ≫ ρY) (hYπ : P.2.π = Er.boundaryIdeal.comap ρY) (hYπ' : Q.2.π = Er'.boundaryIdeal.comap ρY')
    (hYT' : Q.2.Tm = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er'.T'})).comap ρY')
    (V1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p P.1) (ι : V1.V ⟶ P.2.V) (Ka Kb I2 : V1.V.IdealSheafData) (T2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1)
    (J2 K2 : ∀ j, (T2.level j).2.V.IdealSheafData) (Ifff : (T2.level κ.L').2.V.IdealSheafData)
    (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er P.2 ρY V1 ι Ka Kb I2 T2 J2 K2 Ifff)
    (V1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p Q.1) (ι' : V1'.V ⟶ Q.2.V) (Ka' Kb' I2' : V1'.V.IdealSheafData) (T2' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1')
    (J2' K2' : ∀ j, (T2'.level j).2.V.IdealSheafData) (Ifff' : (T2'.level κ.L').2.V.IdealSheafData)
    (H' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er' Q.2 ρY' V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff') :
    ∃ g2 : (T2'.level κ.L').2.V ⟶ (T2.level κ.L').2.V,
      IsPullback g2 (T2'.toBase κ.L' ≫ ι') (T2.toBase κ.L' ≫ ι) gL ∧ Ifff' = Ifff.comap g2 ∧
      ∀ j : Fin κ.L', (K2' j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T2' κ.L' j j.2.le) =
        ((K2 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T2 κ.L' j j.2.le)).comap g2 := by
  obtain ⟨s, Y⟩ := P
  obtain ⟨s', Y'⟩ := Q
  obtain ⟨h, hsm, hπ, hB, hTm, hr0, hstr⟩ := hg
  dsimp only at h
  subst h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.second_half_pullback hPC hMC hFL hK hKU hTP hSF hR f' hf hr hc κ hN hh Y Y' gL ⟨⟨hsm, hπ, hB⟩, hTm, hr0, hstr⟩ ρY ρY'
    hρ hYπ hYπ' hYT' V1 ι Ka Kb I2 T2 J2 K2 Ifff H V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff' H'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.run_pullback (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p) (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootedSetupHom.{u} p)
    (hFD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityDescends.{u} p) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationCommutesWithFlatPullback.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunCommutesWithPullback.{u} p := by
  intro Tr hR κ δ E E' f D D' hE hE' hf hs hD hD' f' hpb hf'
  have hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.principalIdealSheafComap
  have hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comapMulIdealSheaf
  have hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.flatLocalEqualityIff_of_descent hFD
  obtain ⟨-, hOK, hr0, -, hU, -⟩ := hD
  obtain ⟨-, -, hr0', -, hU', -⟩ := hD'
  obtain ⟨hiso, -, hπ0, hTm0, hr00, -, hT1, hιo, hιD, hrg, hK12, hI2, hT2, hsat⟩ := hU
  obtain ⟨hiso', -, hπ0', hTm0', hr00', -, hT1', hιo', hιD', hrg', hK12', hI2', hT2', hsat'⟩ := hU'
  have hh : κ.h + 3 ≤ κ.N := hOK.2.2.1
  have hrr : D'.Er.r0 = D.Er.r0 := hr0'.trans hr0.symm
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codim_eq_or_eq_top hCM f' hf'
  have := hiso
  have := hiso'
  have : Smooth f' := hf'.1
  let g0 : D'.U.X0.V ⟶ D.U.X0.V := D'.U.e0 ≫ f' ≫ inv D.U.e0
  have hge : g0 ≫ D.U.e0 = D'.U.e0 ≫ f' := by simp [g0]
  have hπg : D'.U.X0.π = D.U.X0.π.comap g0 := by
    have hpi : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {D.Er.boundaryFunction})).comap f' =
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {D'.Er.boundaryFunction}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_boundaryIdeal hPC f' hf'
    rw [hπ0, ← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, hpi]
    exact hπ0'
  have hg0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom D.U.X0 D'.U.X0 g0 := by
    refine ⟨⟨inferInstance, hπg, ?_⟩, ?_, hr00'.trans hr00.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext _ _⟩
    · intro m
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.colour_eq_boundary_of_one_colour, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.colour_eq_boundary_of_one_colour, hπg, Scheme.IdealSheafData.support_comap]
      rfl
    · rw [hTm0, ← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_span_rootParameter hPC f' hf',
        hTm0']
  have hI1 : ((D.Er.idealSupParamPow κ.N).comap D.U.e0).comap g0 = (D'.Er.idealSupParamPow κ.N).comap D'.U.e0 := by
    rw [← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_interiorIdealPow hPC f' hf']
  obtain ⟨-, hii⟩ := hTP Tr hR 1 D.U.X0 D'.U.X0 g0 hg0 _ κ.L κ.Θ1 κ.D1 D.U.T1 D.U.J1 D.U.K1 hT1
  obtain ⟨fs, hfs0, hsq⟩ := hii D'.U.T1 D'.U.J1 D'.U.K1 (by rw [hI1]; exact hT1')
  obtain ⟨hgL, hrhoL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stages_comap hg0 hT1 hT1' fs hfs0 (fun j hj => ⟨(hsq j hj).1, (hsq j hj).2.2.2⟩) κ.L
    (Nat.lt_succ_self _)
  have hYπ : (D.U.T1.level κ.L).2.π = D.Er.boundaryIdeal.comap D.U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hT1 κ.L le_rfl, hπ0, ← Scheme.IdealSheafData.comap_comp]
    rfl
  have hYπ' : (D'.U.T1.level κ.L).2.π = D'.Er.boundaryIdeal.comap D'.U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hT1' κ.L le_rfl, hπ0', ← Scheme.IdealSheafData.comap_comp]
    rfl
  have hYT' : (D'.U.T1.level κ.L).2.Tm =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {D'.Er.T'})).comap D'.U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.stage_boundary_eq_comap hT1' κ.L le_rfl, hTm0', ← Scheme.IdealSheafData.comap_comp]
    rfl
  have hρ : D'.U.firstTowerToBase ≫ f' = fs ⟨κ.L, Nat.lt_succ_self _⟩ ≫ D.U.firstTowerToBase := by
    show (D'.U.T1.toBase κ.L ≫ D'.U.e0) ≫ f' = fs ⟨κ.L, Nat.lt_succ_self _⟩ ≫ (D.U.T1.toBase κ.L ≫ D.U.e0)
    rw [Category.assoc, ← hge, ← Category.assoc, ← hrhoL, Category.assoc]
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ D.Er (D.U.T1.level κ.L).2 D.U.firstTowerToBase D.U.firstOpen D.U.ι D.U.Ka D.U.Kb D.U.I2 D.U.T2 D.U.J2 D.U.K2
      D.U.Ifff := ⟨hιo, hιD, hrg, hK12, hI2, hT2, hsat⟩
  have H' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ D'.Er (D'.U.T1.level κ.L).2 D'.U.firstTowerToBase D'.U.firstOpen D'.U.ι D'.U.Ka D'.U.Kb D'.U.I2 D'.U.T2 D'.U.J2
      D'.U.K2 D'.U.Ifff := ⟨hιo', hιD', hrg', hK12', hI2', hT2', hsat'⟩
  obtain ⟨g2, hpb2, hIf, hK2c⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.second_half_pullback_strict hPC hMC hFL hK hKU hTP hSF hR f' hf' hrr hc κ (by omega) hh
    (D.U.T1.level κ.L) (D'.U.T1.level κ.L) (fs ⟨κ.L, Nat.lt_succ_self _⟩) hgL D.U.firstTowerToBase D'.U.firstTowerToBase hρ hYπ hYπ' hYT'
    D.U.firstOpen D.U.ι D.U.Ka D.U.Kb D.U.I2 D.U.T2 D.U.J2 D.U.K2 D.U.Ifff H
    D'.U.firstOpen D'.U.ι D'.U.Ka D'.U.Kb D'.U.I2 D'.U.T2 D'.U.J2 D'.U.K2 D'.U.Ifff H'
  refine ⟨g2, ?_, hIf, ?_, hK2c⟩
  · have hT1pb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_stage_isPullback fs hfs0 (fun j hj => (hsq j hj).1) κ.L (Nat.lt_succ_self _)
    have he : IsPullback g0 D'.U.e0 D.U.e0 f' := IsPullback.of_vert_isIso ⟨hge⟩
    have := (hpb2.paste_vert hT1pb).paste_vert he
    simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, Category.assoc] using this
  · intro j
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst
    rw [(hsq j j.2).2.2.1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp only [Category.assoc]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_transition_down_comm fs (fun j hj => (hsq j hj).1.w) κ.L j j.2.le (Nat.lt_succ_self _), reassoc_of% hpb2.w]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunPullback
