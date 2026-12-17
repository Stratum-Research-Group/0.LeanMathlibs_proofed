import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

def HomogeneousClosureOfNormBounds (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (O' : PointSpace k K) (J : IdealSheaf k K),
    IsOpenSubspace O' F.X → F.G.IsCoveredByHomogeneousCharts O' → IsCoherentIdeal O' J → IsCosupportedIn O' J (pullback F.X F.π) →
    (∀ (Ach : Subalgebra k K) (L : Finset (Fin jj → ℤ)) (fl : (Fin jj → ℤ) → K) (w : LocalSeminorm k K),
      IsNormalAffineChart Ach → F.G.IsHomogeneous Ach → spec Ach ⊆ O' → (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ F.G.pc l) →
      (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) → w ∈ boundaryTube F (spec Ach) →
      ∀ l ∈ L, w.v (fl l) ≤ idealNorm O' J w) →
    F.G.IsHomogeneousIdeal O' (fun R => idealIntegralClosure R (J R))

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def SupOverOneUnitsUntiltField (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (ξ : WittVector p O), IsDistinguished V ξ → ∀ (J : ℕ) (L : Finset (Fin J → ℤ)) (c : (Fin J → ℤ) → UntiltField V ξ),
    ∀ l ∈ L, ∀ r : ℝ≥0, r < untiltFieldNorm V ξ (c l) → ∃ θ : Fin J → (UntiltField V ξ)ˣ, (∀ k, untiltFieldNorm V ξ ((θ k : UntiltField V ξ) - 1) < 1) ∧
      r < untiltFieldNorm V ξ (∑ l' ∈ L, ((∏ k, θ k ^ l' k : (UntiltField V ξ)ˣ) : UntiltField V ξ) * c l')

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
