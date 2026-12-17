import Foliation.Algebra.InertiaFieldOfUnramified
import Foliation.Algebra.UnramifiedOfInertiaField
import Foliation.Algebra.InertiaFieldDescent

universe u

namespace Foliation.Algebra

theorem unramifiedIffLeInertiaField : UnramifiedIffLeInertiaField.{u} := by
  intro P F N _ _ _ _ _ _ _ _ _ _ _ _ _ NN _ I hI F'
  exact ⟨fun h => formallyUnramified_of_le_inertiaField NN I hI F' h, fun h => le_inertiaField_of_formallyUnramified NN I hI F' h⟩

theorem unramifiedDescendsIntegralClosure : UnramifiedDescendsIntegralClosure.{u} :=
  unramifiedDescendsIntegralClosure_of_unramifiedIffLeInertiaField unramifiedIffLeInertiaField

example : (⊤ : IntermediateField ℚ ℚ) ≤ IntermediateField.fixedField (⊤ : Subgroup (ℚ ≃ₐ[ℚ] ℚ)) ↔
    Algebra.FormallyUnramified ℤ (Localization.AtPrime ((⊥ : Ideal (integralClosure ℤ ℚ)).comap
      (Subalgebra.inclusion (inf_le_left :
        integralClosureIn ℤ (⊤ : IntermediateField ℚ ℚ) ≤ integralClosure ℤ ℚ)))) := by
  refine unramifiedIffLeInertiaField.{0} ℤ ℚ ℚ ⊥ ⊤ (fun σ => ?_) ⊤
  have hσ : ∀ x : ℚ, σ x = x := fun x => by
    simp
  simp only [Subgroup.mem_top, true_iff]
  intro x y hy
  have : y = x := Subtype.ext (by rw [hy, hσ])
  rw [this, sub_self]
  exact Ideal.zero_mem _

end Foliation.Algebra
