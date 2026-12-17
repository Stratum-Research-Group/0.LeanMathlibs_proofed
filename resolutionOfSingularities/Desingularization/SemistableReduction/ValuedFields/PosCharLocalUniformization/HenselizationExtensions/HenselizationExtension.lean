import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootInHenselization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SpecialFiberResidue
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot

noncomputable def henselizationBaseExtension {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) : Subfield (TameExtensionCompatibility.ResidueReduction.residueField w) :=
  (IntermediateField.adjoin (residueFieldAt w (⊥ : IntermediateField C Ω))
    (Set.range (fun l => TameExtensionCompatibility.ResidueReduction.residueMap w (W l)) ∪
      insert (TameExtensionCompatibility.ResidueReduction.residueMap w θ0) (TameExtensionCompatibility.ResidueReduction.residueMap w '' (T : Set Ω)))).toSubfield

def liftToHenselization (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ0 : Ω),
    IsSemistableShape w C x W θ0 → ∀ F2 : IntermediateField C Ω, (F2 : Set Ω) = henselization w (grothendieckGroup C x W θ0) →
    ∀ T : Finset Ω, (∀ t ∈ T, rootInHenselization w F2 t) →
    ∃ (θ : Ω) (P : Polynomial (MvPolynomial (Fin s) C)),
      (w θ ≤ 1 ∧ (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
        (P.map (evalWeight C W)).eval θ = 0 ∧ w ((P.map (evalWeight C W)).derivative.eval θ) = 1) ∧
      TameExtensionCompatibility.ResidueReduction.residueMap w θ ∈ henselizationBaseExtension w C W θ0 T ∧
      (∀ a ∈ F2, w a ≤ 1 → TameExtensionCompatibility.ResidueReduction.residueMap w a ∈ henselizationBaseExtension w C W θ0 T) ∧
      (∀ u : Ω, w u ≤ 1 → TameExtensionCompatibility.ResidueReduction.residueMap w u ∈ henselizationBaseExtension w C W θ0 T →
        ∃ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
          (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
          w (evalWeight C W D) = 1 ∧ w (u - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) < 1) ∧
      (∃ c ∈ grothendieckGroup C x W θ, w (θ0 - c) < 1) ∧ ∀ t ∈ T, ∃ c ∈ grothendieckGroup C x W θ, w (t - c) < 1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
