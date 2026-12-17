import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradingCharacters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization DirectSum
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

instance instGradedMonoidPieces : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev DirectSumOfPieces := ⨁ l, G.pc l

def directSumToField : DirectSumOfPieces G →+* K := DirectSum.coeRingHom G.pc

theorem directSumToField_of (l : Fin j → ℤ) (y : G.pc l) : directSumToField G (of (fun l => G.pc l) l y) = y :=
  coeRingHom_of _ _ _

theorem directSumToField_injective : Function.Injective (directSumToField G) := by
  have e : ∀ x, directSumToField G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [directSumToField_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) := G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_directSumToField_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, directSumToField G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, directSumToField G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, directSumToField_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

instance instIsDomainDirectSumOfPieces : IsDomain (DirectSumOfPieces G) := Function.Injective.isDomain (directSumToField G) (directSumToField_injective G)

instance instAlgebraDirectSumOfPieces : Algebra (DirectSumOfPieces G) K := (directSumToField G).toAlgebra

theorem algebraMap_eq_directSumToField : algebraMap (DirectSumOfPieces G) K = directSumToField G := rfl

instance instIsFractionRingDirectSumOfPieces : IsFractionRing (DirectSumOfPieces G) K := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [directSumToField_injective G h]⟩⟩
  · have : (y : DirectSumOfPieces G) ≠ 0 := nonZeroDivisors.ne_zero y.2
    exact IsUnit.mk0 _ (by rw [algebraMap_eq_directSumToField]; exact (map_ne_zero_iff _ (directSumToField_injective G)).2 this)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac z
    obtain ⟨a', rfl⟩ := exists_directSumToField_eq_of_mem_iSup G ha
    obtain ⟨b', rfl⟩ := exists_directSumToField_eq_of_mem_iSup G hb
    have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, map_zero])
    refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    simp only [algebraMap_eq_directSumToField]
    exact div_mul_cancel₀ _ hb0

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant
