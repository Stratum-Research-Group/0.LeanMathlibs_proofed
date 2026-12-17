import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.TorusCharacter
section

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O} {j : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter (γ : Fin j → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)ˣ) (u : Fin j → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ := ((∏ k, γ k ^ u k : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter_add (γ : Fin j → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)ˣ) (l m : Fin j → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter γ (l + m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter γ l * _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter γ m := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext k
  rw [Pi.add_apply, zpow_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter_zero (γ : Fin j → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter γ 0 = 1 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.torusCharacter]
end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.TorusCharacter
