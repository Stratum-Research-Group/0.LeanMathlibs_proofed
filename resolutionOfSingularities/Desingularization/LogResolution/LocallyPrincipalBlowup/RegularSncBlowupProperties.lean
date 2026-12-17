import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBounds
import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.SemistableReduction.SchemeModels.LogResolutionProperties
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

namespace Desingularization.LogResolution.LocallyPrincipalBlowup

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels

universe u

def effectiveCartierLocus {X : Scheme.{u}} (a : X.IdealSheafData) : X.Opens where
  carrier := {x | ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧
    a.ideal U = Ideal.span {f}}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, f, hx, hf, he⟩
    exact ⟨U.1, fun y hy => ⟨U, f, hy, hf, he⟩, U.1.isOpen, hx⟩

variable (k : Type u) [Field k]

def ExistsLogRegularBlowupKeepingSncOfTrdegLE [Desingularization.PerfectBaseField k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0),
  _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F → Algebra.trdeg k K ≤ n →
  ∃ I, F.IsAdmissibleIdeal F.X I ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) ∧ ∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings F.π R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I

def ExistsTwoRegularSncBlowupsOfTrdegLE [Desingularization.PerfectBaseField k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0),
  _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F → Algebra.trdeg k K ≤ n →
  ∃ (I m : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X I ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m) ∧
    (∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback F.X F.π R → (1 : K) ∈ m R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m, IsRegularLocalRing R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) ∧
    ∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings F.π R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m

def ExistsNormalizedBlowupRegularSncPrincipalOfTrdegLE (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X₀ : Scheme.{u})
  [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (I₀ : X₀.IdealSheafData),
  Algebra.trdeg k K ≤ n → (∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support) →
  genericPoint X₀ ∉ I₀.support →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    (∀ R ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R) ∧
    ∀ x : X₀, IsRegularLocalRing (X₀.presheaf.stalk x) → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra x) →
      _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra x) → M₀.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J

end Desingularization.LogResolution.LocallyPrincipalBlowup
