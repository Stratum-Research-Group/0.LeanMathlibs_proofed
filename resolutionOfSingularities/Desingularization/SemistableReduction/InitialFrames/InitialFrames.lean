import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.AbhyankarInequality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

theorem hasTerminalTowerLevel {k : Type u} [Field k] {p : ℕ} : HasTerminalTowerLevel k p := by
  intro K P _ _ _ _ _ v η _ _ _ n t j hj S _
  exact ⟨_, _, InitialModel.isQuotientCoordinates_full_X S hj⟩

theorem existsInitialFrame_of_existsBigExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} (hG : ExistsGradedPBasis k p) (hD : ExistsVirtualCoordinates k p)
    (hB : UniversalPolydiscs.ExistsBigExtension k) : ExistsInitialFrame k p := by
  intro K _ _ v hv hth
  obtain ⟨n, s, t, hsep, hgr, hs⟩ := hG K v hv
  obtain ⟨P, i1, i2, i3, ι, hBig, hι⟩ := InitialModel.exists_big_norm_eq_valuation hB hv
  have htr := InitialModel.card_eq_trdeg_of_isSeparatingTranscendenceBasis hsep
  have hrk := InitialModel.ratRank_add_resTrdeg_le_trdeg hv hBig ι hι
  have hsn : s ≤ n := by
    rw [← htr] at hrk
    exact hs.trans (Nat.cast_le.1 hrk)
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := hD K v hv hth n t hsep P hBig ι hι
  exact ⟨n, t, s, ⟨hv, hth, hsep, hgr, hsn⟩, htr, hs, P, i1, i2, i3, ι, hBig, hι,
    InitialModel.powerSeriesModelTop ι t Φ hΦ, InitialModel.hasNormPreservingFiberCoords_of_level_eq _⟩

end Desingularization.SemistableReduction.AffinoidFrames
