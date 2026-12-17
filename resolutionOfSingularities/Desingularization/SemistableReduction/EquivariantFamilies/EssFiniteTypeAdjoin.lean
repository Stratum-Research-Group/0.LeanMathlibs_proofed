import Desingularization.SemistableReduction.EquivariantFamilies.IsometricFamilyExtension
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseProductCharts
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem trdeg_sup_adjoin_lt_alephZero {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hS : S.Finite) :
    Algebra.trdeg k (K ⊔ adjoin k S : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) < Cardinal.aleph0 := by
  have h1 : K.FG := essFiniteType_iff.1 hK
  have h2 : (K ⊔ adjoin k S).FG := fg_sup h1 (fg_adjoin_of_finite hS)
  have : Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
    essFiniteType_iff.2 h2
  exact trdeg_lt_aleph0 k _

theorem essFiniteType_sup_adjoin {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hS : S.Finite) :
    Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS))

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
