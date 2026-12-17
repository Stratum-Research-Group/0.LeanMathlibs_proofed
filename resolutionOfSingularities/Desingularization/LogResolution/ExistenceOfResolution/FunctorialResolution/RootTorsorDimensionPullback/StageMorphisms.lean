import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsWindowDataHomSigma (P Q : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (g : Q.2.V ⟶ P.2.V) : Prop :=
  ∃ h : Q.1 = P.1, Smooth g ∧ Q.2.π = P.2.π.comap g ∧ (∀ m : Fin Q.1, Q.2.B m = g ⁻¹' P.2.B (Fin.cast h m)) ∧
    Q.2.Tm = P.2.Tm.comap g ∧ Q.2.r0 = P.2.r0 ∧ g ≫ P.2.str = Q.2.str

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.isWindowDataHomSigma_of {s : ℕ} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {g : X'.V ⟶ X.V} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsWindowDataHomSigma ⟨s, X⟩ ⟨s, X'⟩ g :=
  ⟨rfl, h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {I : X0.V.IdealSheafData}
    {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, (T.level j).2.π = X0.π.comap (T.toBase j) := by
  intro j
  induction j with
  | zero => intro _; exact (Scheme.IdealSheafData.comap_id _).symm
  | succ j ih =>
    intro hj
    have h := (hT j (by omega)).2.2.2.2.2.2.1
    rw [h, ih (by omega), ← Scheme.IdealSheafData.comap_comp]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stages_comap {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {g : X1.V ⟶ X0.V} (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 g)
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} {T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1} {I1 : X1.V.IdealSheafData}
    {J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) (hT1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 I1 L Θ D J1 K1)
    (fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V) (h0 : fs ⟨0, Nat.succ_pos L⟩ = g)
    (hsq : ∀ (j : ℕ) (hj : j < L),
      IsPullback (fs ⟨j + 1, Nat.succ_lt_succ hj⟩) (T1.ν j) (T.ν j) (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
      ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T1.level j).2 (J1 j) (T1.ν j) m =
        (fs ⟨j + 1, Nat.succ_lt_succ hj⟩).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T.level j).2 (J j) (T.ν j) m) :
    ∀ (j : ℕ) (hj : j < L + 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsWindowDataHomSigma (T.level j) (T1.level j) (fs ⟨j, hj⟩) ∧ fs ⟨j, hj⟩ ≫ T.toBase j = T1.toBase j ≫ g := by
  intro j
  induction j with
  | zero =>
    intro hj
    refine ⟨?_, ?_⟩
    · rw [h0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.isWindowDataHomSigma_of hg
    · rw [h0]
      show g ≫ 𝟙 X0.V = 𝟙 X1.V ≫ g
      simp
  | succ j ih =>
    intro hj
    have hjL : j < L := by omega
    obtain ⟨⟨hh, hsm, hπ, hB, hTm, hr, -⟩, hrho⟩ := ih (by omega)
    obtain ⟨hpb, hwc⟩ := hsq j hjL
    obtain ⟨-, -, -, -, -, hs, hπs, hTms, hrs, -, -, hBs⟩ := hT j hjL
    obtain ⟨-, -, -, -, -, hs1, hπs1, hTms1, hrs1, -, -, hBs1⟩ := hT1 j hjL
    have hw := hpb.w
    refine ⟨⟨hs1.trans hs.symm, ?_, ?_, ?_, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext _ _⟩, ?_⟩
    · have : Smooth (fs ⟨j, Nat.lt_succ_of_lt hjL⟩) := hsm
      exact MorphismProperty.of_isPullback (P := @Smooth) hpb.flip this
    · rw [hπs1, hπs, hπ, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
    · intro m
      rw [hBs1 m, hwc, hBs]
      rfl
    · rw [hTms1, hTms, hTm, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
    · rw [hrs1, hrs, hr]
    · show fs ⟨j + 1, hj⟩ ≫ (T.ν j ≫ T.toBase j) = (T1.ν j ≫ T1.toBase j) ≫ g
      rw [← Category.assoc, hw, Category.assoc, hrho, Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.secondHalf_comap_of_stages {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hTPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowTowerPullbackExists Tr) (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u})
    (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p) (hOC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowDataRestrictsToOpens.{u} p) (hSat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationSheafExists.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p)
    {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') (hr : Er'.r0 = Er.r0)
    (hc : Er'.c = Er.c ∨ Er'.I = ⊤) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (hN : 2 ≤ κ.N) (hh : κ.h + 3 ≤ κ.N)
    (P Q : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (gL : Q.2.V ⟶ P.2.V) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsWindowDataHomSigma P Q gL) (ρY : P.2.V ⟶ Er.EE) (ρY' : Q.2.V ⟶ Er'.EE)
    (hρ : ρY' ≫ f' = gL ≫ ρY) (hYπ : P.2.π = Er.boundaryIdeal.comap ρY)
    (V1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p P.1) (ι : V1.V ⟶ P.2.V) (Ka Kb I2 : V1.V.IdealSheafData) (T2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1)
    (J2 K2 : ∀ j, (T2.level j).2.V.IdealSheafData) (Ifff : (T2.level κ.L').2.V.IdealSheafData)
    (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er P.2 ρY V1 ι Ka Kb I2 T2 J2 K2 Ifff) :
    ∃ (V1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p Q.1) (ι' : V1'.V ⟶ Q.2.V) (Ka' Kb' I2' : V1'.V.IdealSheafData) (T2' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1')
      (J2' K2' : ∀ j, (T2'.level j).2.V.IdealSheafData) (Ifff' : (T2'.level κ.L').2.V.IdealSheafData),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er' Q.2 ρY' V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff' := by
  obtain ⟨s, Y⟩ := P
  obtain ⟨s', Y'⟩ := Q
  obtain ⟨h, hsm, hπ, hB, hTm, hr0, hstr⟩ := hg
  dsimp only at h
  subst h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.secondHalf_comap hTPE hPC hMC hFL hOC hSat hK f' hf hr hc κ hN hh Y Y' gL ⟨⟨hsm, hπ, hB⟩, hTm, hr0, hstr⟩ ρY ρY' hρ hYπ
    V1 ι Ka Kb I2 T2 J2 K2 Ifff H

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
