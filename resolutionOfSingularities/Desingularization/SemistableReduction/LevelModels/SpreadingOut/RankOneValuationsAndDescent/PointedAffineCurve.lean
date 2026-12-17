import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

structure FunctionFieldForm.PointedAffineCurve (L : FunctionFieldForm g K) where
  Oc : Subalgebra kk L.formField
  fg : Oc.FG
  le : (Oc : Set L.formField) ⊆ L.subfieldIntegers
  pis : L.formUniformizer ∈ Oc
  frac : ∀ y ∈ L.subfieldIntegers, ∃ a ∈ Oc, ∃ u ∈ Oc, u ≠ 0 ∧ u⁻¹ ∈ L.subfieldIntegers ∧ y = a / u
  res : ∀ x ∈ Oc, ∃ c : kk, ∃ y ∈ Oc, x = algebraMap kk L.formField c + L.formUniformizer * y

def IsLocalizationAtUnits (L : FunctionFieldForm g K) (As A' : Subalgebra kk L.formField) : Prop :=
  ∀ x : L.formField, x ∈ As ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

end
end Desingularization.SemistableReduction.LevelSubrings
