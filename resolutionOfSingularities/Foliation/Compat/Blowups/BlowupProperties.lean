import Mathlib
import Foliation.Compat.Blowups.StrictTransform
import Foliation.Compat.Blowups.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace Hironaka
theorem BlowupRestrictsToClosedSubscheme.exists_isBlowup_strictTransform_subscheme (h : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (Desingularization.Blowup.strictTransform π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (Desingularization.Blowup.strictTransform π Z j.ker).subschemeι ≫ π ∧
        Desingularization.Blowup.IsBlowupAlongIdealSheaf ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS
end Hironaka
