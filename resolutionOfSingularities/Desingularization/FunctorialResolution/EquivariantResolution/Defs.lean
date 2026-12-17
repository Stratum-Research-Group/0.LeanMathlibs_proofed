import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantResolution

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup

def globalSections {k K : Type u} [Field k] [Field K] [Algebra k K] (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) : Set K :=
  {f | f ∈ A ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, f ∈ J R}

def ExistsEquivariantResolution : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (r L : ℕ) (ρ : LinearRepresentationData k r L) (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K (r + 2))
    (ι : Type) [Fintype ι] (A : ι → Subalgebra k K) (Λ : Type) [Fintype Λ] (ci cj : Λ → ι) (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (T : K),
    IsRationalAction ρ α → IsChartCover α A ci cj h →
    (∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (S : Finset (Coordinate r L)) (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), (∀ x, c x ∈ coordinateRing r L (A i)) ∧
      h w = 1 + ∑ x ∈ S, (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x - C (identityValue x))) * c x) →
    (∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ F.G.IsInvariant (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) → (∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) →
    (∀ l f, f ∈ F.G.pc l ↔ IsWeightVector α l f) →
    (∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) → T ≠ 0 → (∀ R ∈ F.X, T ∈ R) →
    α T = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) T * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X Coordinate.firstTorus) →
    ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, F.IsAdmissibleIdeal F.X J ∧ (∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.integralClosureIdeal R (J R) = J R) ∧
      (∀ w, ∀ f ∈ globalSections J (A (cj w)),
        α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w)))) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R

end Desingularization.FunctorialResolution.EquivariantResolution
