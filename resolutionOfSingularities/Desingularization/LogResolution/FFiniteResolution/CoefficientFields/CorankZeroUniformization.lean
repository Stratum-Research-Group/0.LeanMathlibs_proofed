import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsGroundChangeSettingOfCorankZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (κ' : Subfield Ω) (r : ℕ) (x' : Fin r → Ω), IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
        Desingularization.MultiplicativelyIndependentValues w x' ∧ 0 < r ∧ Desingularization.rationalRank (Desingularization.restrict w L) = r ∧
        GroundFieldChange.IsGroundChangeSetting p w κ L κ' (IntermediateField.adjoin κ' (Set.range x'))

def AbhyankarExtensionLocalUniformization : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (κ' : Subfield Ω) (r : ℕ) (x' : Fin r → Ω), 0 < r →
    IsTriviallyValued w κ' → Desingularization.MultiplicativelyIndependentValues w x' → Desingularization.MonomialChartUniformization κ' (Desingularization.restrict w (IntermediateField.adjoin κ' (Set.range x')))

def ExistsThickGroundChangeSettingOfCorankZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (κ' : Subfield Ω) (r : ℕ) (x' : Fin r → Ω), IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
        Desingularization.MultiplicativelyIndependentValues w x' ∧ 0 < r ∧ Desingularization.rationalRank (Desingularization.restrict w L) = r ∧
        GroundFieldChange.IsThickGroundChangeSetting p w κ L κ' (IntermediateField.adjoin κ' (Set.range x'))

theorem localUniformizationOfCorankZero_of_thickGroundChange (h1 : ExistsThickGroundChangeSettingOfCorankZero.{u} p) (h2 : AbhyankarExtensionLocalUniformization.{u}) (hC : GroundFieldChange.MonomialChartUniformizationDescendsOfThickGroundChange.{u} p) :
    ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationOfCorankZero p Ω w := by
  intro Ω _ _ _ w hc κ L hκ hL hpos
  have h := h1 Ω w hc κ L hκ hL hpos
  refine h.elim fun κ' h => h.elim fun r h => h.elim fun x' hx => ?_
  exact hC Ω w hc κ L κ' _ hx.2.2.2.2.2 (h2 Ω w κ' r x' hx.2.2.2.1 hx.1 hx.2.2.1)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
