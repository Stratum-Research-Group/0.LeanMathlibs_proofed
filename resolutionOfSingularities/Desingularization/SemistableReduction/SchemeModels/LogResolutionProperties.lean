import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

def LogResolutionIsoOverRegularLocus (n : ℕ) : Prop :=
  ∀ X : Scheme.{u}, Desingularization.IsProjectiveVariety k X → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), Desingularization.IsResolutionIsoOver π U ∧
      (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧ Desingularization.SemistableReduction.IsStrictNormalCrossingsComplement W (π ⁻¹ᵁ U)

def LogResolutionOfSeparatedFiniteTypeSchemes (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsIntegral X → IsSeparated f →
    LocallyOfFiniteType f → QuasiCompact f → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), Desingularization.IsResolutionIsoOver π U ∧
      (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧ Desingularization.SemistableReduction.IsStrictNormalCrossingsComplement W (π ⁻¹ᵁ U)

def RegularNormalCrossingsModelOfInitialFrame [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F →
  Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion F (Desingularization.SemistableReduction.SchemeModels.trivialChain F) → ∃ (I m : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X I ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m) ∧
    (∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback F.X F.π R → (1 : K) ∈ m R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m, IsRegularLocalRing R) ∧
    ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R
end Desingularization.SemistableReduction.SchemeModels
