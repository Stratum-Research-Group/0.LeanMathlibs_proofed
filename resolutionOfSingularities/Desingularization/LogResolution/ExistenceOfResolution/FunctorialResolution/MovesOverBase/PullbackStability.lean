import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PullbackStability
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.pullbackStable (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableComapOfPowerBound.{u} p := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableComapOfPowerBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable
  intro sB Bs I hI s X ρ hOver O _ _ _ Vp hAC _ χ L γ _ χ' L' γ' _ j j' _ _ hM
  obtain ⟨χB, LB, γB, jB, jB', hB, hopen, hjB, hjB', hIm, hIm', hSC, hd⟩ := hM
  have := hopen
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ I χ j χB jB hIm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ I χ' j' χB jB' hIm']
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ≤
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB (χB.C.equation p)) (jB (∏ i, χB.C.coord i ^ χB.C.α i)) : ℝ) := by
    rw [hOver.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ _ χ j χB jB hIm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le_of_span Vp χB jB _ _ hB.2.2.2.2.1
  obtain ⟨k, hk⟩ : ∃ k, Bs.N = k + 1 := ⟨Bs.N - 1, by have := Bs.one_le_N; omega⟩
  have hk' : Bs.N - 1 = k := by omega
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_const_on_ball Vp hAC χB Bs.X.π I k (fun U => hk' ▸ hI U) _ hB.2.2.2.2.1 jB jB' hjB hjB' hSC ?_
  rw [← hk]
  exact hd.trans_le (pow_le_pow_left₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_nonneg Vp χ j _) hπ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PullbackStability
