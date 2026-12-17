import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LinearDisjointnessCriteria
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LinearDisjointnessMap
open scoped TensorProduct

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem free_linearlyDisjoint : FreeLinearlyDisjoint.{u} := LinearDisjointness.linearlyDisjoint_of_free

theorem linearlyDisjoint {p : ℕ} [Fact p.Prime] : LinearlyDisjoint.{u} p := by
  intro k₀ Ω _ _ _ _ A B m y hyA hyB halg hsep hML
  let f : Ω →ₐ[k₀] AlgebraicClosure Ω := IsScalarTower.toAlgHom k₀ Ω (AlgebraicClosure Ω)
  apply LinearDisjointness.linearlyDisjoint_of_map f
  refine LinearDisjointness.linearlyDisjoint_of_separable p (A.map f) (B.map f) m (f ∘ y) (fun i => ⟨y i, hyA i, rfl⟩)
    (LinearDisjointness.algebraicIndependent_map f B y hyB) ?_ (LinearDisjointness.isSeparable_map f A hsep)
    (LinearDisjointness.separable_iff_linearlyDisjoint_map f p B hML)
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  have key := LinearDisjointness.isAlgebraic_map f _ (halg a ha)
  rwa [IntermediateField.adjoin_map, ← Set.range_comp] at key

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
