import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalk
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem spansFractionField_stalkSubalgebra (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (M.stalkSubalgebra x) := by
  intro y
  obtain ⟨z, rfl⟩ := M.bij.2 y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.presheaf.stalk x) z
  have hb0 : algebraMap (S.presheaf.stalk x) S.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : ∀ c : S.presheaf.stalk x,
      M.φ (algebraMap (S.presheaf.stalk x) S.functionField c) = stalkToField M x c := fun _ => rfl
  refine ⟨stalkToField M x a, stalkToField_mem_stalkSubalgebra M a, stalkToField M x b, stalkToField_mem_stalkSubalgebra M b, ?_, ?_⟩
  · rw [← e]
    exact fun h => hb0 (M.bij.1 (h.trans (map_zero M.φ).symm))
  · rw [map_div₀, e, e]

end Desingularization.SemistableReduction.SchemeModels.Normalization
