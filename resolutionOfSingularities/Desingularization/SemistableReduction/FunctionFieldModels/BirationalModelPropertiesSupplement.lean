import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

def ExistsModelOfProjectiveVariety : Prop := ∀ X₀ : Scheme.{u}, IsProjectiveVariety k X₀ → ∃ (_ : IsIntegral X₀) (K : Type u) (_ : Field K)
  (_ : Algebra k K) (_ : FunctionFieldModel X₀ k K), ∀ n : ℕ, topologicalKrullDim X₀ ≤ n → Algebra.trdeg k K ≤ n

def RegularLocusIsOpen [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S],
  FunctionFieldModel S k K → IsOpen {x : S | IsRegularLocalRing (S.presheaf.stalk x)}

def NormalizedBlowupEqNormalizationBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  (∀ R ∈ W, R ∈ _root_.Desingularization.LogRegularModels.spec R) → (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = _root_.Desingularization.LogRegularModels.spanIn R T) → _root_.Desingularization.LogRegularModels.normalizedBlowup W J = normalization (blowup W J)

def IdealOfIdealSheafCoherent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf I)

def IdealSheafOfCoherentIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J → ∃ I : S.IdealSheafData, I ≠ ⊥ ∧ ∀ x, M.idealOfIdealSheaf I (M.stalkSubalgebra x) = J (M.stalkSubalgebra x)

def ExistsValuationCenter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) (W : _root_.Desingularization.LogRegularModels.Model k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → (∀ R ∈ W, ∃ R₀ ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R R₀) →
  ∀ R ∈ W, (1 : K) ∉ _root_.Desingularization.LogRegularModels.pullback F.X F.π R → ∃ w ∈ F.link, w.HasCenter R

def RegularModelOfInitialFrame [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0), GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F →
  GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion F (trivialChain F) → ∃ (I m : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X I ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m) ∧
    (∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R) ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback F.X F.π R → (1 : K) ∈ m R) ∧
    ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m, IsRegularLocalRing R

def InitialFrameTrivialChainProperty [Desingularization.PerfectBaseField k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0),
  GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F → Algebra.trdeg k K ≤ n → GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion F (trivialChain F)

def RegularOfStrictNormalCrossings [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R → IsRegularLocalRing R

def ExistsInitialFrameOfModel [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K), (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks π →
  (∀ x, IsPrincipalAt π (M.stalkSubalgebra x)) → (∀ x, (1 : K) ∈ π (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x)) →
  ∃ F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0, F.X = M.spaceOfStalks ∧ F.π = π ∧ GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F
end Desingularization.SemistableReduction.SchemeModels

