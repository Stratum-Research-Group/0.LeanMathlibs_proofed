import Foliation.AllRanks.Resolution.ContainsTransformsEnd
import Foliation.AllRanks.Resolution.InvariantStatements
import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution

theorem invariantLexLt_inv_of_isChartDatum : AnyUniverse.InvariantDropsOnBlowupChart.{u} := by
  obtain ⟨hd1, -, hb4, h1a, h1b, -, h2, -, h3, -⟩ := invariant_statements
  exact invariantLexLt_inv_of_isChartDatum_of_prior h1a h1b hb4 hd1 h2 h3 blowupChartIsDatum

end Foliation.AllRanks.Resolution

end
