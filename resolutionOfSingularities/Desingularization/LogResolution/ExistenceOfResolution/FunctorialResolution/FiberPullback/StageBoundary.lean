import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.TowerStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRuns
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.StageBoundary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.comap_le_of_local_eq {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N : ℕ) (ρ : X ⟶ Er.EE)
    (hUU : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ ((Er.idealSupParamPow N).comap ρ).ideal W = ((Er.paramPowIdeal N).comap ρ).ideal W) :
    Er.I.comap ρ ≤ (Er.paramPowIdeal N).comap ρ := by
  have hle : Er.I.comap ρ ≤ (Er.idealSupParamPow N).comap ρ :=
    Scheme.IdealSheafData.comap_mono (f := ρ) le_sup_left
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun W : {W : X.affineOpens // ((Er.idealSupParamPow N).comap ρ).ideal W = ((Er.paramPowIdeal N).comap ρ).ideal W} => W.1) ?_ ?_
  · refine TopologicalSpace.Opens.ext ?_
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall,
      Set.mem_iUnion]
    intro x
    obtain ⟨W, hxW, hW⟩ := hUU x
    exact ⟨⟨W, hW⟩, hxW⟩
  · rintro ⟨W, hW⟩
    rw [← hW]
    exact hle W

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.stage_boundary_eq_comap {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {I : X0.V.IdealSheafData}
    {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, (T.level j).2.Tm = X0.Tm.comap (T.toBase j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact (Scheme.IdealSheafData.comap_id _).symm
  | succ j ih =>
    intro hj
    have h := (hT j (by omega)).2.2.2.2.2.2.2.1
    rw [h, ih (by omega), ← Scheme.IdealSheafData.comap_comp]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.StageBoundary
