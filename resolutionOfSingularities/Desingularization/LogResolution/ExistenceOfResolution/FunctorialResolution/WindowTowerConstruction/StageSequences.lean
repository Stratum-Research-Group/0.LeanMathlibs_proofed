import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage {s0 : ℕ} (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) where
  s : ℕ
  X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s
  ρ : X.V ⟶ X0.V

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StepOutput {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0) where
  D : ℕ
  Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants
  J : S.X.V.IdealSheafData
  K : S.X.V.IdealSheafData
  s' : ℕ
  X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s'
  ν : X'.V ⟶ S.X.V

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.BoundaryPowLeComap {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (I : X0.V.IdealSheafData) (M : ℕ) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0) : Prop :=
  ∀ U : S.X.V.affineOpens, S.X.π.ideal U ^ M ≤ (I.comap S.ρ).ideal U

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.IsGoodStep (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (I : X0.V.IdealSheafData) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0)
    (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StepOutput S) : Prop :=
  0 < o.D ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSupOnBallsIdeal S.X (I.comap S.ρ) o.D o.J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants (Tr _) o.Θ S.X o.J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal (Tr _) o.Θ S.X o.J o.K ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup o.ν o.K ∧ o.s' = o.Θ.s' ∧ o.X'.π = S.X.π.comap o.ν ∧ o.X'.Tm = S.X.Tm.comap o.ν ∧
    o.X'.r0 = S.X.r0 ∧ o.X'.n = S.X.n ∧ o.ν ≫ S.X.str = o.X'.str ∧
    ∀ m : Fin o.s', o.X'.B m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) o.Θ S.X o.J o.ν m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.rootIdeal_pow_eq_boundary {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : X.Tm ^ X.r0 = X.π :=
  Scheme.IdealSheafData.ext (funext fun U => by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, X.Tm_pow U])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowDataOfBlowup {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (s' : ℕ) (W : Scheme.{u}) (ν : W ⟶ X.V) (B : Fin s' → Set W)
    (hcrs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (ν ≫ X.str) (X.π.comap ν) B) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (X.Tm.comap ν))
    (hd : ∀ w : W, ringKrullDim (W.presheaf.stalk w) ≤ X.n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s' where
  V := W
  str := ν ≫ X.str
  π := X.π.comap ν
  B := B
  crs := hcrs
  Tm := X.Tm.comap ν
  Tm_inv := hT
  r0 := X.r0
  Tm_pow := fun U => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.rootIdeal_pow_eq_boundary X, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  n := X.n
  dim_le := hd
  r0_ge := X.r0_ge

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.exists_stepOutput_isGoodStep (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealBallStable.{u} p)
    {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (I : X0.V.IdealSheafData) (M : ℕ) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.BoundaryPowLeComap I M S) :
    ∃ o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StepOutput S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.IsGoodStep Tr I S o := by
  obtain ⟨D, hD, J, hJ⟩ := hEx S.s S.X (I.comap S.ρ) M h
  have hBS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable S.X J := hB S.s S.X (I.comap S.ρ) D J hJ
  obtain ⟨hZ1, hZ2, hZ3, -, -⟩ := (hR S.s).2
  obtain ⟨Θ, hΘ⟩ := hZ1 S.X J hBS
  obtain ⟨K, hK, -⟩ := hZ2 Θ S.X J hBS hΘ
  obtain ⟨-, ⟨W, ν, hν, -⟩, hall⟩ := hZ3 Θ S.X J K hBS hΘ hK
  obtain ⟨hcrs, -, hT, hd⟩ := hall W ν hν
  refine ⟨⟨D, Θ, J, K, Θ.s', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowDataOfBlowup S.X Θ.s' W ν _ hcrs hT hd, ν⟩, hD, hJ, hΘ, hK, hν, rfl, rfl, rfl, rfl, rfl, rfl,
    fun m => rfl⟩

section
variable (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealBallStable.{u} p)
  {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (I : X0.V.IdealSheafData) (M : ℕ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StepOutput S := by
  classical
  exact if h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.BoundaryPowLeComap I M S then Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.exists_stepOutput_isGoodStep Tr hR hEx hB I M S h)
    else ⟨0, ⟨0, 0, Fin.elim0, 0, 0⟩, ⊤, ⊤, S.s, S.X, 𝟙 _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isGoodStep_nextStep (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.BoundaryPowLeComap I M S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.IsGoodStep Tr I S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M S) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep
  rw [dif_pos h]
  exact Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.exists_stepOutput_isGoodStep Tr hR hEx hB I M S h)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.TowerStage X0
  | 0 => ⟨s0, X0, 𝟙 _⟩
  | j + 1 => ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (stageSeq j)).s', (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (stageSeq j)).X',
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (stageSeq j)).ν ≫ (stageSeq j).ρ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.boundaryPowLeComap_stageSeq (hM : ∀ U : X0.V.affineOpens, X0.π.ideal U ^ M ≤ I.ideal U) :
    ∀ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.BoundaryPowLeComap I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j)
  | 0 => fun U => by
    show X0.π.ideal U ^ M ≤ (I.comap (𝟙 _)).ideal U
    rw [Scheme.IdealSheafData.comap_id]
    exact hM U
  | j + 1 => by
    have ih := boundaryPowLeComap_stageSeq hM j
    obtain ⟨-, -, -, -, -, -, hπ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isGoodStep_nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j) ih
    intro U
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j).X.π ^ M ≤ I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j).ρ :=
      Scheme.IdealSheafData.le_def.mpr fun U => by
        rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]; exact ih U
    have h2 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j).X.π ^ M).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j)).ν ≤
        (I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j).ρ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j)).ν :=
      Scheme.IdealSheafData.comap_mono _ h1
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← hπ, ← Scheme.IdealSheafData.comap_comp] at h2
    have h3 := Scheme.IdealSheafData.le_def.mp h2 U
    rw [Scheme.IdealSheafData.ideal_pow] at h3
    exact h3

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0 where
  Xs j := ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (j + 1)).s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (j + 1)).X⟩
  ν j := match j with
    | 0 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M 0)).ν
    | k + 1 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (k + 1))).ν

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.supOnBallsIdealSeq : ∀ j, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).level j).2.V.IdealSheafData
  | 0 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M 0)).J
  | k + 1 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (k + 1))).J

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowIdealSeq : ∀ j, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).level j).2.V.IdealSheafData
  | 0 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M 0)).K
  | k + 1 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (k + 1))).K

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageMap : ∀ j, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).level j).2.V ⟶ X0.V
  | 0 => 𝟙 _
  | k + 1 => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M (k + 1)).ρ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.ν_comp_stageMap : ∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).ν k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageMap Tr hR hEx hB I M k = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageMap Tr hR hEx hB I M (k + 1)
  | 0 => rfl
  | _ + 1 => rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.rho_eq_stageMap : ∀ j, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).toBase j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageMap Tr hR hEx hB I M j
  | 0 => rfl
  | k + 1 => by
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).ν k ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M).toBase k = _
    rw [rho_eq_stageMap k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.ν_comp_stageMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isBlowupTower_windowTower (hM : ∀ U : X0.V.affineOpens, X0.π.ideal U ^ M ≤ I.ideal U) (L : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowTower Tr hR hEx hB I M) I L (fun j => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j)).Θ)
      (fun j => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.nextStep Tr hR hEx hB I M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.stageSeq Tr hR hEx hB I M j)).D) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.supOnBallsIdealSeq Tr hR hEx hB I M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowIdealSeq Tr hR hEx hB I M) := by
  intro j _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.rho_eq_stageMap]
  cases j with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isGoodStep_nextStep Tr hR hEx hB I M _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.boundaryPowLeComap_stageSeq Tr hR hEx hB I M hM 0)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | succ k =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isGoodStep_nextStep Tr hR hEx hB I M _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.boundaryPowLeComap_stageSeq Tr hR hEx hB I M hM (k + 1))
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerExists_of_supOnBalls (p : ℕ) [Fact p.Prime] (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealBallStable.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerExists.{u} p := by
  intro Tr hR s0 X0 I M hM L
  exact ⟨_, _, _, _, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.isBlowupTower_windowTower Tr hR hEx hB I M hM L⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
