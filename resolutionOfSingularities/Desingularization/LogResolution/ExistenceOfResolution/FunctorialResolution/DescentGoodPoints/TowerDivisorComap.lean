import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.TowerDivisorComap
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.tower_divisor_eq_comap (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (I : X0.V.IdealSheafData)
    (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j ≤ L, (T.level j).2.π = X0.π.comap (T.toBase j) := by
  intro j
  induction j with
  | zero =>
    intro _
    change X0.π = X0.π.comap (𝟙 _)
    rw [Scheme.IdealSheafData.comap_id]
  | succ j ih =>
    intro hj
    have hjL : j < L := hj
    rw [(h j hjL).2.2.2.2.2.2.1, ih hjL.le]
    change _ = X0.π.comap (T.ν j ≫ T.toBase j)
    rw [Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.divisor_eq_comap_after_upgrade_run (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) :
    (U.T2.level κ.L').2.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.secondTowerToBase := by
  obtain ⟨-, -, hX0, -, -, -, hT1, -, hMor, -, -, -, hT2, -⟩ := hU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.tower_divisor_eq_comap Tr U.T2 _ _ _ _ _ _ hT2 κ.L' le_rfl, hMor.1.2.1,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.tower_divisor_eq_comap Tr U.T1 _ _ _ _ _ _ hT1 κ.L le_rfl, hX0]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.mem_support_comap_span_iff {X Y : Scheme.{u}} (h : Y ⟶ X) (g : Γ(X, ⊤)) (y : Y) :
    y ∈ (((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap h).support : Set Y) ↔
      ¬ IsUnit (Y.presheaf.germ ⊤ y trivial (h.appTop g)) := by
  rw [Scheme.IdealSheafData.support_comap]
  change h.base y ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support : Set X) ↔ _
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, ← Scheme.mem_basicOpen_top,
    ← Scheme.preimage_basicOpen_top, Scheme.mem_zeroLocus_iff]
  constructor
  · intro H hy
    exact H g (Ideal.subset_span rfl) hy
  · intro H f hf hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [Scheme.basicOpen_mul] at hy
    exact H hy.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.TowerDivisorComap
