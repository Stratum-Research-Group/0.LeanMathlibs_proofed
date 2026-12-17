import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ReductionToLocalUniformization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

def residueIndependence {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) (θ : Ω)
    (m : ℕ) : Prop :=
  ∀ a : Fin m → MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C),
    ∑ i : Fin m, MvPolynomial.aeval (BaseValuationRing w W) (a i) * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ (i : ℕ) = 0 →
      ∀ i, MvPolynomial.aeval (BaseValuationRing w W) (a i) = 0

def reductionPolynomial {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) (θ : Ω)
    (m : ℕ) : Prop :=
  0 < m ∧ (∃ P : Polynomial (MvPolynomial (Fin s) (valuationRing C w)), P.natDegree = m ∧
      w (MvPolynomial.aeval W P.leadingCoeff) = 1 ∧ (P.map (MvPolynomial.aeval W).toRingHom).eval θ = 0) ∧
    residueIndependence w C W θ m

def henselizationReduction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → ∃ θ' : Ω, IsSemistableShape w C x W θ' ∧ henselization w (grothendieckGroup C x W θ') = henselization w (grothendieckGroup C x W θ) ∧
      ∃ m : ℕ, reductionPolynomial w C W θ' m

def valuationRingReduction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (m : ℕ),
    IsSemistableShape w C x W θ → reductionPolynomial w C W θ m → OrthogonalTheta w C x W θ ∧ IsOrthogonalTheta w C x W θ

theorem reduction_eq_of_lift_of_root {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    (hH : henselizationReduction p w C) (hO : valuationRingReduction p w C) : IsReductionToLocalUniformization p w C := fun hp hS r s x W θ hsh => by
  obtain ⟨θ', hsh', hh, m, hm⟩ := hH hp hS r s x W θ hsh
  obtain ⟨ho, hP⟩ := hO hp hS r s x W θ' m hsh' hm
  exact ⟨θ', hsh', ho, hP, hh⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
