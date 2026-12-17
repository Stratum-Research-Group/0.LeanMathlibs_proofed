import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

def IdealNormGeneratedOnChart (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (O' : PointSpace k K)
    (Ach : Subalgebra k K) (J : IdealSheaf k K), IsOpenSubspace O' F.X → IsNormalAffineChart Ach → spec Ach ⊆ F.X → IsCoherentIdeal O' J →
    IsCosupportedIn O' J (pullback F.X F.π) → boundaryTube F (spec Ach) ⊆ boundaryTube F O' →
    ∃ T : Finset K, (∀ f ∈ T, f ∈ Ach) ∧ ∀ w ∈ boundaryTube F (spec Ach), idealNorm O' J w = ⨆ f ∈ T, w.v f

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
