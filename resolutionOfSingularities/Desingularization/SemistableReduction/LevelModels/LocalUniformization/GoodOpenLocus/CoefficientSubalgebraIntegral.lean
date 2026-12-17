import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousComponent

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents

universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d : ℕ}

theorem mem_coeffSubalgebra_of_isIntegral_of_unitFamily {m : ℕ} {t : Fin m → Fin r → kˣ} {z : ModelRing k r c d}
    (hz : IsIntegral (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) z) :
    z ∈ (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) :=
  mem_coeffSubalgebra_of_isIntegral hz

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
