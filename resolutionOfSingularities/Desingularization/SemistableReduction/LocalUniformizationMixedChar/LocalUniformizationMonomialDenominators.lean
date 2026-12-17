import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ValuedFunctionFields

open Desingularization.SemistableReduction.PositiveCharUniformization

def LocalUniformizationMonomialDenominatorsMixedChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] [CharZero C] (vC : Valuation C ℝ≥0),
    IsAlgClosedNontrivialCountableValued vC → vC (p : C) < 1 → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      IsEssFiniteTypeValuationExtension vC v → HasLocalUniformizationMonomialDenominators vC v

def LocalUniformizationMonomialDenominatorsResidueChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] (vC : Valuation C ℝ≥0),
    IsAlgClosedNontrivialCountableValued vC → vC (p : C) < 1 → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      IsEssFiniteTypeValuationExtension vC v → HasLocalUniformizationMonomialDenominators vC v

end Desingularization.SemistableReduction.ValuedFunctionFields
