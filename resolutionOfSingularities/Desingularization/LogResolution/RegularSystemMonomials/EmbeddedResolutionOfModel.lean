import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.EmbeddedResolutionAndPrincipalization
import Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.ParametersOfNormalCrossings
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBounds
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

variable (k : Type u) [Field k]

def RegularOfTransverseCut : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ R : Subalgebra k K) [IsLocalRing R] (c : ℕ),
  Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c → IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S S' : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧ Disjoint S S' ∧
    _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)} ∧ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (z i : K)) '' (S' : Set (Fin m)))

def EmbeddedResolutionOfModel [Desingularization.PerfectBaseField k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X₀ : Scheme.{u}) [IsIntegral X₀]
  [QuasiSeparatedSpace X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (ISg : X₀.IdealSheafData) (h : ℕ)
  (ξ : Fin h → Subalgebra k K) (c : Fin h → ℕ),
  Algebra.trdeg k K ≤ n → (∀ x, IsRegularLocalRing (X₀.presheaf.stalk x)) → genericPoint X₀ ∉ ISg.support →
  (∀ i, ξ i ∈ M₀.spaceOfStalks) → (∀ i, 0 < c i) → (∀ i j, ξ i ≤ ξ j → i = j) → (∀ i, (1 : K) ∈ M₀.idealOfIdealSheaf ISg (ξ i)) →
  (∀ i, ∀ R ∈ M₀.spaceOfStalks, R ≤ ξ i → (1 : K) ∈ M₀.idealOfIdealSheaf ISg R → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (M₀.idealOfIdealSheaf ISg) (ξ i) R (c i)) →
  (∀ R ∈ M₀.spaceOfStalks, ∀ i j, i ≠ j → R ≤ ξ i → R ≤ ξ j → (1 : K) ∉ M₀.idealOfIdealSheaf ISg R) →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg)) R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg)) R') ∧
    (∀ R ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg) R → (1 : K) ∈ J R) ∧
    (∀ i, ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, R' ≤ ξ i → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg)) (ξ i) R' (c i)) ∧
    (∀ i j, ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, R' ≤ ξ i → R' ≤ ξ j → i = j)

end Desingularization.LogResolution.RegularSystemMonomials
