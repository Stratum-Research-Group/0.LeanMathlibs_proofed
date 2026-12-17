import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.PolynomialReduction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.CyclicExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def UnramifiedLift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (F : IntermediateField C Ω) (G : Polynomial Ω) (θ : Ω), GaloisGroupEquivCyclic w F →
    (∀ i, G.coeff i ∈ F ∧ w (G.coeff i) ≤ 1) → w θ ≤ 1 → G.eval θ = 0 →
    w ((derivative G).eval θ) = 1 →
      IsIntegral F θ ∧
      (minpoly (ResidueReduction.specialFiberResidueField (w := w) F.toSubfield) (ResidueReduction.residueMap w θ)).natDegree = (minpoly F θ).natDegree ∧
      (∀ c : Fin (minpoly F θ).natDegree → Ω, (∀ j, c j ∈ F) →
        w (∑ j, c j * θ ^ (j : ℕ)) = Finset.univ.sup fun j => w (c j)) ∧
      (∀ b ∈ adjoin F ({θ} : Set Ω), b ≠ 0 → ∃ a ∈ F, w b = w a) ∧
      (∀ b ∈ adjoin F ({θ} : Set Ω), w b ≤ 1 →
        ResidueReduction.residueMap w b ∈ adjoin (ResidueReduction.specialFiberResidueField (w := w) F.toSubfield) ({ResidueReduction.residueMap w θ} : Set (ResidueReduction.residueField w)))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
