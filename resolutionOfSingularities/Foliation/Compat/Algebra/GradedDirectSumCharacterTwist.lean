import Foliation.Compat.Algebra.CharacterLinearIndependence
import Desingularization.SemistableReduction.LogChartAlgebra.GradedDirectSum
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Batteries.Tactic.Alias
namespace Foliation.Compat.Algebra.TorusCharacter end Foliation.Compat.Algebra.TorusCharacter

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra.TorusCharacter
open Desingularization.LogRegularModels Foliation.Compat.Torification DirectSum
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)
def _root_.Foliation.Compat.Algebra.TorusCharacter.characterTwist (t : Fin j → kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.GradedDirectSum G →+* Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.GradedDirectSum G :=
  DirectSum.toSemiring (fun l => (of (fun l => G.pc l) l).comp (DistribSMul.toAddMonoidHom (G.pc l) (Foliation.Compat.Algebra.TorusCharacter.character l t)))
    (by
      rw [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, Foliation.Compat.Algebra.TorusCharacter.character_apply, Foliation.Compat.Algebra.TorusCharacter.characterUnits_zero, Units.val_one,
        one_smul]
      rfl)
    (by
      intro i i' a b
      simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, DirectSum.of_mul_of]
      congr 1
      apply Subtype.ext
      simp only [SetLike.coe_gMul, SetLike.val_smul, Foliation.Compat.Algebra.TorusCharacter.character_apply, Foliation.Compat.Algebra.TorusCharacter.characterUnits_add, Units.val_mul]
      rw [smul_mul_smul_comm])
theorem _root_.Foliation.Compat.Algebra.TorusCharacter.characterTwist_of (t : Fin j → kˣ) (l : Fin j → ℤ) (y : G.pc l) :
    Foliation.Compat.Algebra.TorusCharacter.characterTwist G t (of (fun l => G.pc l) l y) = of (fun l => G.pc l) l (Foliation.Compat.Algebra.TorusCharacter.character l t • y) := by
  rw [Foliation.Compat.Algebra.TorusCharacter.characterTwist, DirectSum.toSemiring_of]
  rfl
theorem _root_.Foliation.Compat.Algebra.TorusCharacter.character_mul_character_inv (l : Fin j → ℤ) (t : Fin j → kˣ) : Foliation.Compat.Algebra.TorusCharacter.character l t * Foliation.Compat.Algebra.TorusCharacter.character l t⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]
theorem _root_.Foliation.Compat.Algebra.TorusCharacter.characterTwist_comp_characterTwist_inv (t : Fin j → kˣ) : (Foliation.Compat.Algebra.TorusCharacter.characterTwist G t).comp (Foliation.Compat.Algebra.TorusCharacter.characterTwist G t⁻¹) = RingHom.id _ := by
  refine DirectSum.ringHom_ext fun l y => ?_
  rw [RingHom.comp_apply, RingHom.id_apply, Foliation.Compat.Algebra.TorusCharacter.characterTwist_of, Foliation.Compat.Algebra.TorusCharacter.characterTwist_of, smul_smul, Foliation.Compat.Algebra.TorusCharacter.character_mul_character_inv, one_smul]
theorem _root_.Foliation.Compat.Algebra.TorusCharacter.characterTwist_injective (t : Fin j → kˣ) : Function.Injective (Foliation.Compat.Algebra.TorusCharacter.characterTwist G t) := by
  have h : ∀ x, Foliation.Compat.Algebra.TorusCharacter.characterTwist G t⁻¹ (Foliation.Compat.Algebra.TorusCharacter.characterTwist G t x) = x := fun x => by
    simpa only [inv_inv, RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun (Foliation.Compat.Algebra.TorusCharacter.characterTwist_comp_characterTwist_inv G t⁻¹) x
  exact Function.LeftInverse.injective h
noncomputable def _root_.Foliation.Compat.Algebra.TorusCharacter.fractionFieldCharacterTwist (t : Fin j → kˣ) : K →+* K :=
  IsFractionRing.lift (A := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.GradedDirectSum G) (K := K) (g := (Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.inclusion G).comp (Foliation.Compat.Algebra.TorusCharacter.characterTwist G t)) ((Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.inclusion_injective G).comp (Foliation.Compat.Algebra.TorusCharacter.characterTwist_injective G t))
end Foliation.Compat.Algebra.TorusCharacter
