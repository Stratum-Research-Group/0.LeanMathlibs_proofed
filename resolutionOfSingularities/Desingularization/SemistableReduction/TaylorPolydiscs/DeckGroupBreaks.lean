import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFactorizationOfDeckGroupBreaks
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RamificationBreaks
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem deckGroupBreaks : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p :=
  ramificationBreak_of_integralInverseFunction (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p)) Desingularization.NonarchimedeanAnalysis.orthoPBasisPreservedBySeparableAdjoin_of_prime (existsUniqueTaylorMap p) integralInverseFunction (fibersOverExtensions k p)

theorem hasFlatLevelOfFinitePairs_of_closed : AffinoidFrames.HasFlatLevelOfFinitePairs k p := hasFlatLevelOfFinitePairs_of_deckGroupBreaks k p (deckGroupBreaks k p)

end Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
