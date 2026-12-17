import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueGenerator
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.LocalToricity
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem uniformizerForm_mem_subalgebra {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (ν : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ ν :=
  ν.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
