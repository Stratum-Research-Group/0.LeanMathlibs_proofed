import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.formUniformizer_mem_subfieldIntegers (L : FunctionFieldForm g K) : L.formUniformizer ∈ L.subfieldIntegers := ⟨L.ϖ, L.mem, L.lt.le, L.embedding_formUniformizer_eq_uniformizer⟩

end

end Desingularization.SemistableReduction.LevelSubrings
