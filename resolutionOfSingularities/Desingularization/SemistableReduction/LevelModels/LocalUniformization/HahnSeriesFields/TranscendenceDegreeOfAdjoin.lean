import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]

theorem trdeg_sup_adjoin_finite {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (AbsorbingWords.RealHahnSeriesField κ)) (hS : S.Finite) :
    Algebra.trdeg k (K ⊔ adjoin k S : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) < Cardinal.aleph0 := by
  have hfg : (K ⊔ adjoin k S).FG := fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS)
  have : Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) :=
    essFiniteType_iff.2 hfg
  exact trdeg_lt_aleph0 k _

theorem essFiniteType_sup_adjoin {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (AbsorbingWords.RealHahnSeriesField κ)) (hS : S.Finite) :
    Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS))

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
