import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.BoundarySupports
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.FirstTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_of_isSupOnBallsIdeal (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p) {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (ρ : X.V ⟶ Bs.X.V) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V))
    (I J : X.V.IdealSheafData) (D : ℕ) (hD : 0 < D) (hMS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable Bs X ρ I)
    (hIs : (I.support : Set X.V) ⊆ X.π.support) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSupOnBallsIdeal X I D J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ J :=
  hI sB Bs s X ρ hO hC hV I J D hD hMS hIs hJ.1 hJ.2.1 hJ.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_step (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoveStable.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseStableUnderNormalizedBlowup.{u} p) {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) {s : ℕ}
    (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V)) (J K : X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ J) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X J K) {s' : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s')
    (ν : X'.V ⟶ X.V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (hP : IsProper ν) (hπ : X'.π = X.π.comap ν) (hstr : ν ≫ X.str = X'.str)
    (hiso : IsIso (ν ∣_ X.π.support.compl)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ K ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X' (ν ≫ ρ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X' (ν ≫ ρ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X' (ν ≫ ρ) (𝟙 X'.V) := by
  have h := hW s T hT Θ sB Bs X ρ hO hC hV J K hJ hA hK
  obtain ⟨hO', hC', hE'⟩ := hS sB Bs s X ρ hO hC s' X' ν ⟨K, hN, hK.2.1⟩ hP hπ hstr ⟨X.π.support.compl, rfl, hiso⟩
  exact ⟨h.1, hO', hC', hE' (h.2 X'.V ν hN)⟩

section
variable {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.firstTower_over_closed_equivariant_stable (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoveStable.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseStableUnderNormalizedBlowup.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p)
    (hPS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableComapOfPowerBound.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItselfMoveClosed.{u} p) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerStepProperIsoOffBoundary.{u} p)
    (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hRu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) (hN : 1 ≤ κ.N)
    (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π) :
    ∀ i ≤ κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (𝟙 (U.T1.level i).2.V) ∧
      (i < κ.L → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (U.J1 i) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (U.K1 i)) := by
  obtain ⟨-, -, hπ0, -, -, -, hT1, -⟩ := hU
  have hIN : ∀ W : U.X0.V.affineOpens, U.X0.π.ideal W ^ (κ.N - 1) ≤ ((Er.idealSupParamPow κ.N).comap U.e0).ideal W :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.boundary_pow_pred_le_comap_ideal U hπ0
  have hJK : ∀ i < κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (𝟙 (U.T1.level i).2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (U.J1 i) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level (i + 1)).2 (U.T1.toBase (i + 1)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level (i + 1)).2 (U.T1.toBase (i + 1)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level (i + 1)).2 (U.T1.toBase (i + 1)) (𝟙 (U.T1.level (i + 1)).2.V) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (U.K1 i) := by
    intro i hi hO hC hV
    obtain ⟨hD, hSB, hA, hWI, hNB, -, hπ, -, -, -, hstr, -⟩ := hT1 i hi
    obtain ⟨hPr, hIso⟩ := hTP Tr hRu 1 U.X0 _ κ.L κ.Θ1 κ.D1 U.T1 U.J1 U.K1 hT1 i hi
    have hIs : ((((Er.idealSupParamPow κ.N).comap U.e0).comap (U.T1.toBase i)).support : Set (U.T1.level i).2.V) ⊆
        (U.T1.level i).2.π.support := by
      rw [hO.2.1]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.support_comap_subset _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_subset_of_pow_le hIN)
    have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_of_isSupOnBallsIdeal hI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) hO hC hV _ (U.J1 i) (κ.D1 i) hD
      (hPS 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) ((Er.idealSupParamPow κ.N).comap U.e0) hIN _ (U.T1.level i).2 (U.T1.toBase i) hO) hIs hSB
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_step hW hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (Tr _) (hRu _).1 (κ.Θ1 i) (U.T1.level i).2 (U.T1.toBase i) hO hC hV
      (U.J1 i) (U.K1 i) hJ hA hWI (U.T1.level (i + 1)).2 (U.T1.ν i) hNB hPr hπ hstr hIso
    exact ⟨hJ, h.2.1, h.2.2.1, h.2.2.2, h.1⟩
  have hQ : ∀ i ≤ κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T1.level i).2 (U.T1.toBase i) (𝟙 (U.T1.level i).2.V) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨h1, h2, h3, -⟩ := hB 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi)
      exact ⟨h1, h2, h3⟩
    | succ i ih =>
      intro hi
      obtain ⟨hO, hC, hV⟩ := ih (by omega)
      obtain ⟨-, h1, h2, h3, -⟩ := hJK i (by omega) hO hC hV
      exact ⟨h1, h2, h3⟩
  intro i hi
  obtain ⟨hO, hC, hV⟩ := hQ i hi
  refine ⟨hO, hC, hV, fun hi' => ?_⟩
  obtain ⟨hJ, -, -, -, hK⟩ := hJK i hi' hO hC hV
  exact ⟨hJ, hK⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.FirstTower
