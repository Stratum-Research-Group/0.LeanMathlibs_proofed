import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.LocalUniformization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm (IsSemistableShape grothendieckGroup)

def ChartRefinement (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ M : Finset Ω,
      (∀ m ∈ M, IsPureMonomial w C x W θ m) →
      ∃ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' ∧ ∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m

def Monomialization (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ ψ ∈ grothendieckGroup C x W θ, ψ ≠ 0 → ∃ M : Finset Ω,
      (∀ m ∈ M, IsPureMonomial w C x W θ m) ∧
      ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → (∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m) →
        DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' ψ

def DenominatorClearing (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ A : Subalgebra (valuationRing C w) Ω, IsAffine w (grothendieckGroup C x W θ) A →
      ∃ Φ : Finset Ω, (∀ φ ∈ Φ, φ ∈ grothendieckGroup C x W θ ∧ φ ≠ 0) ∧
        ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → (∀ φ ∈ Φ, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' φ) →
          ClearingDenominators w C (LocalizedCoordinateRing w C π x' W θ) x' A

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
