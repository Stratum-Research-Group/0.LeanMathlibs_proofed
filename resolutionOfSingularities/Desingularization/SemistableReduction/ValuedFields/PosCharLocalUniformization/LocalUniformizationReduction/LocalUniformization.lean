import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

noncomputable def InitialDivisor {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω) :
    IntermediateField C Ω :=
  IntermediateField.adjoin C (Set.range x ∪ Set.range W)

def OrthogonalTheta {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Prop :=
  ∃ m : ℕ, (∀ c : Fin m → Ω, (∀ i, c i ∈ InitialDivisor C x W) →
      w (∑ i, c i * θ ^ (i : ℕ)) = Finset.univ.sup fun i => w (c i)) ∧
    ∀ b ∈ grothendieckGroup C x W θ, ∃ c : Fin m → Ω, (∀ i, c i ∈ InitialDivisor C x W) ∧ b = ∑ i, c i * θ ^ (i : ℕ)

noncomputable def chartCoordinate {Ω : Type u} [Field Ω] {C : Subfield Ω} {r : ℕ} (π : C) (x : Fin r → Ω) : Ω :=
  algebraMap C Ω π / ∏ i, x i

noncomputable def BlowupChartRing {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (π : C) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Subalgebra (valuationRing C w) Ω :=
  Algebra.adjoin (valuationRing C w) ({chartCoordinate π x} ∪ Set.range x ∪ Set.range W ∪ {θ})

noncomputable def LocalizedCoordinateRing {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (π : C) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Set Ω :=
  valuationCenter w (BlowupChartRing w C π x W θ)

def Monomialization {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r : ℕ} (R : Set Ω)
    (x : Fin r → Ω) (ψ : Ω) : Prop :=
  ∃ γ : C, γ ≠ 0 ∧ ∃ e ∈ R, w e = 1 ∧ ∃ a : Fin r → ℤ, ψ = algebraMap C Ω γ * e * ∏ i, x i ^ a i

def LocalUniformizationGeneral {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (R : Set Ω) (ψ : Ω) : Prop :=
  ∃ ϖ : C, w (algebraMap C Ω ϖ) < 1 ∧ ∃ g ∈ R, ψ = algebraMap C Ω ϖ * g

def DetectsValuationCenter {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r : ℕ} (R : Set Ω)
    (x : Fin r → Ω) (ψ : Ω) : Prop :=
  Monomialization w C R x ψ ∧ (w ψ ≤ 1 → ψ ∈ R) ∧ (w ψ < 1 → LocalUniformizationGeneral w C R ψ)

def ClearingDenominators {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r : ℕ} (R : Set Ω)
    (x : Fin r → Ω) (A : Subalgebra (valuationRing C w) Ω) : Prop :=
  (∀ a ∈ A, a ∈ R) ∧ ∀ f ∈ R, ∃ b ∈ A, Monomialization w C R x b ∧ f * b ∈ A

def IsAdmissible {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r : ℕ} (x : Fin r → Ω)
    (π : C) (x' : Fin r → Ω) : Prop :=
  (∃ γ : Fin r → C, (∀ i, γ i ≠ 0) ∧ ∀ i, x' i = x i / algebraMap C Ω (γ i)) ∧
    (∀ i, w (x' i) < 1) ∧ π ≠ 0 ∧ w (algebraMap C Ω π) < w (∏ i, x' i)

def IsPureMonomial {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) (m : Ω) : Prop :=
  ∃ γ : C, γ ≠ 0 ∧ ∃ a : Fin r → ℤ, ∃ e : Ω, m = algebraMap C Ω γ * (∏ i, x i ^ a i) * e ∧
    ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → e ∈ LocalizedCoordinateRing w C π x' W θ ∧ w e = 1

def LocalUniformizationOfRefinement (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ M : Finset Ω,
      (∀ m ∈ M, IsPureMonomial w C x W θ m) →
      ∃ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' ∧ ∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m

def LocalUniformizationOfMonomialization (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ ψ ∈ grothendieckGroup C x W θ, ψ ≠ 0 → ∃ M : Finset Ω,
      (∀ m ∈ M, IsPureMonomial w C x W θ m) ∧
      ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → (∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m) →
        DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' ψ

def LocalUniformizationOfClearingDenominators (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ A : Subalgebra (valuationRing C w) Ω, IsAffine w (grothendieckGroup C x W θ) A →
      ∃ Φ : Finset Ω, (∀ φ ∈ Φ, φ ∈ grothendieckGroup C x W θ ∧ φ ≠ 0) ∧
        ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → (∀ φ ∈ Φ, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' φ) →
          ClearingDenominators w C (LocalizedCoordinateRing w C π x' W θ) x' A

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
