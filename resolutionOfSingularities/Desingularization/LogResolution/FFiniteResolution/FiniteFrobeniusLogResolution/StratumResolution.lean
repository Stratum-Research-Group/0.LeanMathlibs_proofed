import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def StratumResolutionOfCodimZero : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c m s : ℕ) (E : Fin r → IdealSheaf k A.K) (φ σ : IdealSheaf k A.K),
  StratumHypotheses A ξ r c E φ σ → c = 0 → A.HasCodimLE m → A.ResolvedForSmaller m s →
  ∃ J, A.IsStable J ∧ (∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J R) ∧ (∀ R ∈ normalizedBlowup A.space J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R) ∧
    ∀ R ∈ A.space, σ R ⊆ φ R → IsMonomialIdeal A.F.π J R
def ExistsStableIdealSncAlongInsertedStratum : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) (D : Set (Subalgebra k A.K))
  (ξ : Subalgebra k A.K) (r m s : ℕ), IsPrincipalBoundaryComponentIdeals A φ E → A.HasCodimLE m → A.ResolvedForSmaller m s → IsStratumGenericPoint A φ ξ r → s < r → D.Finite →
  (∀ ξ' ∈ D, (∃ r', 0 < r' ∧ IsStratumGenericPoint A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → IsSimpleNormalCrossingsAt A.F.π R) →
  (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ D) →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ' ∈ insert ξ D, ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ' → IsSimpleNormalCrossingsAt A.boundaryIdeal R
def ExistsStableIdealSncAboveRank : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (m s : ℕ), A.IsStable φ → (∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) →
  A.HasCodimLE m → A.ResolvedForSmaller m s →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → IsStratumGenericPoint A φ ξ r → ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
