import Desingularization.SemistableReduction.SeriesFamilies.WallTorification
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorificationBlowupOnWall
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace MulIdeal
variable {k : Type u} [Field k]

end MulIdeal

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallTorification_of_extendStrictlyStableIdeal (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hWO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen k) (hTS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorusIdealStrictlyStableOnWall k) (hTG : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificationBlowupPreservesGoodOnWall k)
    (hB : SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCG : ClosureExtensionProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallTorification k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  by_cases hV0 : (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ).Nonempty
  · have hop := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).1
    obtain ⟨-, hSI, -, hCo⟩ := hTS A B i μ N M a b Ξ hc hM ha hb hΞ
    obtain ⟨I, d, hI, hnbl, hpull⟩ := hExtUp B Ξ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ)
      (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) hΞ hop hV0 hSI hCo
    refine ⟨I, d + 1, d.succ_pos, hI, ?_, ?_⟩
    · intro R'' h
      rw [hnbl] at h
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
      exact ⟨R0, hR0, hdom⟩
    · intro R' hR' hw
      have hRV : R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ := ⟨hR', hw⟩
      refine ⟨?_, ?_⟩
      · rw [hpull R' hRV, MulIdeal.mulIdeal_powIdeal_mulIdeal_eq_succ]
      · intro hgood R'' hR'' hdom
        refine hTG A B i μ N M a b Ξ hc hM ha hb hΞ R' hRV hgood R'' ?_
        have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
        have hΞidl : Desingularization.LogRegularModels.IsCoherentIdeal B.space Ξ := hΞ.1.1
        have hW := hN.var hXv hΞidl
        obtain ⟨g, hg⟩ := hW.2.2.1 R' hR'
        rw [hnbl] at hR''
        exact MulIdeal.mem_blowup_singleton_of_dominates hB hV hCG (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M) hW.1 hop hV0 hSI.1 hRV g hg _ rfl hR'' hdom
  · refine ⟨Ξ, 1, one_pos, hΞ, fun R'' h => ⟨R'', h, le_rfl, subset_rfl⟩, ?_⟩
    intro R' hR' hw
    exact absurd ⟨R', hR', hw⟩ hV0

end Desingularization.SemistableReduction.BallFamilies
