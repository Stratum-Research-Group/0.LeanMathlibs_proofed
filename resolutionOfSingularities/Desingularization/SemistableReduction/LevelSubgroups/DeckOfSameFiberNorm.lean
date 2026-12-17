import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.PolynomialActionOfDeckGroup
import Desingularization.SemistableReduction.LevelSubgroups.AdaptedSetOfDeckGroup
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupOfResidueClasses
import Desingularization.SemistableReduction.LevelSubgroups.DeckExistencePerfectBase
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem existsDeckOfSameFiberNorm : ExistsDeckTransformationOfSameFiberNorm k p :=
  existsDeckOfSameFiberNorm_of_perfectBaseField (fiberPointHomogeneity k p) (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p)) Desingularization.NonarchimedeanAnalysis.orthoPBasisPreservedBySeparableAdjoin_of_prime (fiberHomogeneity k p)
    UniversalPolydiscs.existsUniqueTaylorMap UniversalPolydiscs.FlatLevelCriteria.isometryExtends Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (levelTaylorProperties _) (fullLevelProperties k p)

end Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria
