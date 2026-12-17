import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootInHenselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def HasSemistableShapeAfterRootExtraction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), IsSemistableShape w C x W θ →
    ∀ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω) (F1 : IntermediateField C Ω), IsTamelyRamified p N w C x W θ x' θ' →
      (F1 : Set Ω) = henselization w (grothendieckGroup C x' W θ') → ∀ n : ℕ, 0 < n → ¬ p ∣ n →
      ∀ T : Finset Ω, (∀ t ∈ T, rootInHenselization w F1 t) →
      ∃ (x'' : Fin r → Ω) (θ'' : Ω), (∀ i, x'' i ^ n = x' i) ∧ IsSemistableShape w C x'' W θ'' ∧
        (∃ c ∈ grothendieckGroup C x'' W θ'', w (θ' - c) < 1) ∧ ∀ t ∈ T, ∃ c ∈ grothendieckGroup C x'' W θ'', w (t - c) < 1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
