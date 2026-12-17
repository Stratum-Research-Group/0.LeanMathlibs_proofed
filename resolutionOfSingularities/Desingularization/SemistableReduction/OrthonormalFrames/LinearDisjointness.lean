import Desingularization.SemistableReduction.OrthonormalFrames.LinearDisjointTensorInclusion
import Desingularization.SemistableReduction.OrthonormalFrames.LinearDisjointMap
open scoped TensorProduct

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames

theorem linearDisjointOfFreeAlgClosed : LinearDisjointOfFreeAlgClosed.{u} := LinearDisjointness.linearDisjoint_of_free_of_algClosed

theorem linearDisjointOfPrimarySeparable {p : ℕ} [Fact p.Prime] : LinearDisjointOfPrimarySeparable.{u} p := by
  intro k₀ Ω _ _ _ _ A B m y hyA hyB halg hsep hML
  let f : Ω →ₐ[k₀] AlgebraicClosure Ω := IsScalarTower.toAlgHom k₀ Ω (AlgebraicClosure Ω)
  apply LinearDisjointness.linearDisjoint_of_linearDisjoint_map f
  refine LinearDisjointness.linearDisjoint_of_algebraicIndependent_of_isAlgClosed p (A.map f) (B.map f) m (f ∘ y) (fun i => ⟨y i, hyA i, rfl⟩)
    (LinearDisjointness.algebraicIndependent_map f B y hyB) ?_ (LinearDisjointness.mem_bot_of_isSeparable_map f A hsep)
    (LinearDisjointness.linearIndependent_pow_map f p B hML)
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  have h := LinearDisjointness.isAlgebraic_map f _ (halg a ha)
  rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h

end Desingularization.SemistableReduction.AffinoidFrames
