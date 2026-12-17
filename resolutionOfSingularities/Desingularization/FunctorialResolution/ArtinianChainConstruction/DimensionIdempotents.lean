import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotents
universe u

section

open Polynomial

noncomputable section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotentsSumToOne : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (s : Finset ℕ) (e : ℕ → K), _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → ∑ D ∈ s, _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = 1

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotentsAnnihilateFitting : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A],
    Algebra.FiniteType k A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    ∀ (s : Finset ℕ) (e : ℕ → K), _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → ∀ {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    ∀ D ∈ s, (∀ j < D, ∀ x ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalSetEqBlowupChart : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    ∀ (c c' : K), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c * c') →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' = (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotents
