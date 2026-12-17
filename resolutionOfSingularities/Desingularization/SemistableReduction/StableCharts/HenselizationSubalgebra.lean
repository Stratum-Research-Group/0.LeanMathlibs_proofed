import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleMonomials
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace AdjoinTupleMonomialSum
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nonempty_henselizationSubalgebra_of_isGaussTuple [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (C : MonomialChart (normValuation Ω) L) :
    Nonempty (LocalHenselizationToricRefinement.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a))) := by
  obtain ⟨C'', hR, -⟩ := existsProductChart hw L C N a hG
  exact LocalHenselizationToricRefinement.nonempty_henselizationSubalgebra (chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_perfectField (normValuation Ω) hw)) C'' hR

end AdjoinTupleMonomialSum
end Desingularization.SemistableReduction.FormalFlows
