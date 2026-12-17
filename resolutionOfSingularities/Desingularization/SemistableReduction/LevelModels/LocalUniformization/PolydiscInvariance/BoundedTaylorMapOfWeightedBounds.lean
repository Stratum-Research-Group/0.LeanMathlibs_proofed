import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparableBoundedExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedTaylorMapAndExchange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnSomePolydisc
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsBoundedTaylorMap_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hB : PowerSeriesExtensionProperties vk) : ExistsBoundedTaylorMap vk := by
  intro Ω _ _ w hR K' e y β hy hβ
  obtain ⟨ρ, hρ, hρK, hρy⟩ := exists_taylorMap_of_algebraicIndependent hB K' y hy
  have hρb : ∀ x, IsBoundedOnSomePolydisc w (ρ x) := by
    refine isBoundedOnSomePolydisc_of_generators hWeightedBoundProperties w hR _ ρ hρ _ rfl ?_
    rintro x hx (hxK | ⟨j, rfl⟩)
    · rw [hρK x hxK]; exact isBoundedOnSomePolydisc_C hWeightedBoundProperties w hR x
    · rw [hρy j]; exact (isBoundedOnSomePolydisc_add_and_sub hWeightedBoundProperties w (isBoundedOnSomePolydisc_C hWeightedBoundProperties w hR _) (isBoundedOnSomePolydisc_X hWeightedBoundProperties w _)).1
  have : FiniteDimensional (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y))
      (IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (Set.range β)) :=
    IntermediateField.finiteDimensional_adjoin (fun x ⟨j, hj⟩ => hj ▸ (hβ j).isIntegral)
  have : Algebra.IsSeparable (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y))
      (IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (Set.range β)) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2 (fun x ⟨j, hj⟩ => hj ▸ hβ j)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y))
      (IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (Set.range β))
  have hFθ : IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) {(α : Ω)} =
      IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (Set.range β) := by
    have := congrArg IntermediateField.lift hα
    rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
  have hθsep : IsSeparable (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (α : Ω) := by
    have h1 := Algebra.IsSeparable.isSeparable (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) α
    unfold IsSeparable at h1 ⊢
    rw [show (α : Ω) = algebraMap _ Ω α from rfl, minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective _ Ω)]
    exact h1
  obtain ⟨ν, hνc, hνE, hνb⟩ := exists_bounded_extend_adjoin_of_isSeparable hWeightedBoundProperties w hR _ ρ hρ hρb (α : Ω) hθsep
  have hEq : IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y ∪ Set.range β) =
      (IntermediateField.adjoin (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) {(α : Ω)}).restrictScalars k := by
    rw [hFθ]
    exact (IntermediateField.adjoin_adjoin_left (F := k) (S := (K' : Set Ω) ∪ Set.range y) (Set.range β)).symm
  let ν' := ν.comp (IntermediateField.equivOfEq hEq).toAlgHom
  have hν'c : ∀ x, constantCoeff (ν' x) = (x : Ω) := fun x => hνc _
  have hν'b : ∀ x, IsBoundedOnSomePolydisc w (ν' x) := fun x => hνb _
  obtain ⟨r, hr, hrb⟩ := exists_isBoundedOnPolydisc_one_of_constantCoeff_eq_zero hWeightedBoundProperties w
    (fun j => ν' ⟨β j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ - C (β j))
    (fun j => (isBoundedOnSomePolydisc_add_and_sub hWeightedBoundProperties w (hν'b _) (isBoundedOnSomePolydisc_C hWeightedBoundProperties w hR _)).2)
    (fun j => by rw [map_sub, hν'c, constantCoeff_C, sub_self])
  refine ⟨ν', r, hr, hν'c, fun x hx => ?_, fun j => ?_, hrb⟩
  · have hx0 : x ∈ IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y) :=
      IntermediateField.subset_adjoin k _ (Or.inl hx)
    rw [← hρK x hx]
    exact hνE x hx0 _
  · rw [← hρy j]
    exact hνE (y j) (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)) _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
