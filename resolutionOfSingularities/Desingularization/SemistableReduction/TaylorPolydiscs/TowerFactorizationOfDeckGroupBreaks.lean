import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.PropertyImplications
import Desingularization.SemistableReduction.TaylorPolydiscs.FibersOverExtensions
import Desingularization.SemistableReduction.TaylorPolydiscs.HomogeneousPolydiscOfRadicialSubfield
import Desingularization.SemistableReduction.PthRootSeries.PthRootCharts
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrderPAutomorphisms
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem fibersOverExtensions : FiberThroughOriginOverExtensions k p := fibersOverExtensions_of_charP (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p))

theorem existsHomogeneousPolydisc : ExistsHomogeneousPolydisc k p :=
  existsHomogeneousPolydisc_of_thickOfRadicialSubfield (tangentSystemIsFiberSystem k p) (fiberSystemBaseChangeVolume k p) (fiberSystemHomogeneous k p) isometryExtends (existsBigExtension k)
    (ArtinSchreierDiscs.thickOfRadicialSubfield_of_existsAlmostOrthogonalPBasis (AlgClosedValuedFields.AlgClosedValuedFields.existsAlmostOrthogonalPBasis p))

theorem hasFlatLevelOfFinitePairs_of_deckGroupBreaks (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) : AffinoidFrames.HasFlatLevelOfFinitePairs k p :=
  hasFlatLevelOfFinitePairs_of_existsHomogeneousPolydisc k p orderPAutIsTranslation hB (fibersOverExtensions k p) (existsHomogeneousPolydisc k p)

end Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
