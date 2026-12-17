import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TorificationChartLogRegular
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem torificationBlowupPreservesGood (hB : SubalgebraSpectrumProperties k) (hMG : UnramifiedOverMonoidAlgebraGood k) (hGL : MuInvariantChartDescends k) (hTC : TorificationLatticeSplits) (hExistsTorificationData : ExistsTorificationData k)
    (hTCh : QuotientUnramifiedOverMonomials k) : TorificationBlowupPreservesGood k := by
  intro K K' _ _ _ _ i μ E M c g hT R' hR' hG R'' hR''
  obtain ⟨D⟩ := hExistsTorificationData i μ E M c g hT R' hR' hG
  obtain ⟨A₀, χ₀, hχ₀, hA₀, hsp₀, hU₀, hR'B⟩ := hTCh i μ E M c g hT R' hR' D
  have hgR : i g ∈ R' := le_of_mem_spec hR' hT.g_mem
  obtain ⟨gl, hglp, hch, hR''A, hRR, hgood⟩ :=
    exists_torificChart_isLogRegular_of_mem_normalizedBlowup hB hMG hTC hT.pos hT.top hgR D A₀ χ₀ hχ₀ hA₀ hsp₀ hU₀ hR'B hR''
  refine ⟨hgood, ?_⟩
  exact isLogRegular_comap_of_mem_spec_torificChart hMG hGL hTC hT.pos hT.tr hT.top hgR hT.g_ne D A₀ χ₀ hχ₀ hA₀ hU₀ gl hglp hch hR''A hRR

end Desingularization.SemistableReduction.BallFamilies
