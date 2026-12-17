import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ChartPredatum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem exists_semistableModel {k : Type u} [Field k] {p : ℕ} : maximalDenseEmbedding k p := by
  intro K P _ _ _ _ _ v η _ _ _ n t j hj S _
  exact ⟨_, _, InitialCharts.isLevel_top S hj⟩

theorem initial_degree_bound {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} (hG : GradedExistence k p) (hD : InitialDatum k p)
    (hB : HullDynamics.largeExtension k) : InitialDomain k p := by
  intro K _ _ v hv hth
  obtain ⟨n, s, t, hsep, hgr, hs⟩ := hG K v hv
  obtain ⟨P, i1, i2, i3, ι, hBig, hι⟩ := InitialCharts.exists_large_index hB hv
  have htr := InitialCharts.transcendenceDegree_eq hsep
  have hrk := InitialCharts.rank_le hv hBig ι hι
  have hsn : s ≤ n := by
    rw [← htr] at hrk
    exact hs.trans (Nat.cast_le.1 hrk)
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := hD K v hv hth n t hsep P hBig ι hι
  exact ⟨n, t, s, ⟨hv, hth, hsep, hgr, hsn⟩, htr, hs, P, i1, i2, i3, ι, hBig, hι,
    InitialCharts.chartPredatum ι t Φ hΦ, InitialCharts.index_eq_top _⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
