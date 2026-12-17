import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.UnitIdealNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ClopenRanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.untiltIdealNorm_top (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ⊤ = 1 := by
  refine le_antisymm ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.one_le_norm_of_unit_ideal Vp χ j hj)
  apply csSup_le
  · refine ⟨_, 1, ?_, rfl⟩
    rw [Scheme.IdealSheafData.comap_top]
    exact ⟨1, by simp [Scheme.IdealSheafData.ideal_top], map_one _⟩
  · rintro r ⟨s, -, rfl⟩
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.torusStable_top {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ ⊤ := by
  refine ⟨⟨fun U f _ => ?_, ?_, ?_⟩, ?_⟩
  · rw [Scheme.IdealSheafData.ideal_top]
    exact Submodule.mem_top
  · intro x hx
    exact absurd hx (by simp)
  · intro O _ _ _ Vp _ _ χ L γ _ j j' hj hj' _ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.untiltIdealNorm_top Vp χ j hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.untiltIdealNorm_top Vp χ j' hj']
  · intro O _ _ _ Vp _ _ χ L γ _ χ' L' γ' _ j j' hj hj' _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.untiltIdealNorm_top Vp χ j hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.untiltIdealNorm_top Vp χ' j' hj']
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.range_subset_of_isClopen {R : Type u} [CommRing R] [IsDomain R] {Y : Scheme.{u}}
    (c : Spec (CommRingCat.of R) ⟶ Y) {T : Set Y} (hT : IsClopen T) (y : Spec (CommRingCat.of R))
    (hy : c.base y ∈ T) : Set.range c.base ⊆ T := by
  have : IrreducibleSpace (Spec (CommRingCat.of R)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum R))
  have hpc : _root_.IsPreconnected (Set.range c.base) := by
    have := (IsIrreducible.isConnected
      (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of R)))).isPreconnected.image c.base
      c.base.hom.continuous.continuousOn
    rwa [Set.image_univ] at this
  exact hpc.subset_isClopen hT ⟨c.base y, ⟨y, rfl⟩, hy⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ClopenRanges
