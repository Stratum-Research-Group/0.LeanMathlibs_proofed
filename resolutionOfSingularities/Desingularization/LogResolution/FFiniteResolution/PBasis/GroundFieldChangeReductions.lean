import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

def SmallValuationMemPowOfRegularModel : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
    ∀ (R : Subalgebra κ L) {m : ℕ} (z : Fin m → R), Desingularization.IsRegularLocalModel (Desingularization.restrict w L) R z →
    ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a : R, w ((a : L) : Ω) < ε → a ∈ Ideal.span (Set.range z) ^ N

def ExistsSeparableDenseGenerator : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ∀ (κ' : Subfield Ω) (ι : κ →+* κ') (ρ : ℝ≥0), ρ < 1 → (∀ a : κ, w (((ι a : κ') : Ω) - (a : Ω)) ≤ ρ) →
    (∀ a : κ', a ≠ 0 → w (a : Ω) = 1) → InValuationClosure w (κ' : Set Ω) (L : Set Ω) →
    ∀ {m N : ℕ} (t₀ : Fin m → Ω) (τ : Fin N → L), IsPBasis p τ → (∀ i, InValuationClosure w {t₀ i} (L : Set Ω)) →
    (∀ i, InValuationClosure w {((τ i : L) : Ω)} (IntermediateField.adjoin κ' (Set.range t₀) : Set Ω)) →
    ∃ y : Ω, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      InValuationClosure w (L : Set Ω) (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) ∧
      InValuationClosure w (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) (L : Set Ω)

def CompletionOfPBasisLemmas : Prop :=
  InjectiveOfPIndependentImage.{u} p → ExistsFGPBasisSubalgebraBetween.{u} p → RegularLocalizationOfPBasisSubalgebra.{u} p → IsPBasisOfUnitTransitionMatrix.{u} p → IsPBasisRegularParamsAppendResidueLift.{u} p → ExistsLiftModPowOfPIndepConductor.{u} p →
    PBasisLiftUniqueOfAdicComplete.{u} p → ExistsConductorPBasisLocalization.{u} p → SmallValuationMemPowOfRegularModel.{u} p → PBasisNormedUniqueness.{u} p → MonomialChartUniformizationDescendsOfThickGroundChange.{u} p

def ChangeOfGroundFieldOfPBasisLemmas : Prop :=
  PBasisLiftUniqueOfAdicComplete.{u} p → PBasisLiftUniqueOfNilpotent.{u} p → ExistsSeparableDenseGenerator.{u} p → PDegreeAddTrdeg.{u} p → HasUniquePDegreeOfFrobeniusFinite.{u} p → FrobeniusFiniteOfHasPDegree.{u} p →
    PBasisNormedUniqueness.{u} p → ExistsNormalizedGroundChangeThick.{u} p

def CompletionOfPBasisLemmasAndResidueBasis : Prop := HasUniquePDegreeOfFrobeniusFinite.{u} p → IsPBasisFractionRing.{u} p → CompletionOfPBasisLemmas.{u} p

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
