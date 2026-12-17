import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.PositiveCharUniformization

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

def IsCompleteValuation {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ a : ℕ → Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (a m - a n) < ε) →
    ∃ b : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (a n - b) < ε

noncomputable def restrictChart {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    Valuation C ℝ≥0 := w.comap C.subtype

noncomputable def restrictExtension {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (L : IntermediateField C Ω) : Valuation L ℝ≥0 := w.comap (algebraMap L Ω)

def LocalUniformizationSetting (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  CharP Ω p ∧ IsAlgClosed Ω ∧ IsCompleteValuation w ∧ IsAlgClosedNontrivialCountableValued (restrictChart w C)

def invariant {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (L : IntermediateField C Ω) (r s c : ℕ) : Prop :=
  IsRationalRank (restrictChart w C) (restrictExtension w L) r ∧ IsResidueFieldTrdeg (restrictChart w C) (restrictExtension w L) s ∧ HasTranscendenceBasisOfCard C L (r + s + c)

def henselization {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (L : IntermediateField C Ω) : Set Ω :=
  {a | IsSeparable L a ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ L, w (a - b) < ε}

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic
