import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IntegralClosureInvariantOfNormBound (V : PerfectCompleteValuation p O) (k : Type u) [CommRing k] [IsLocalRing k] (κ : Type u) [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (O' : PointSpace k K) (J : IdealSheaf k K),
    F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → IsOpenSubspace O' F.X → F.G.IsCoveredByHomogeneousCharts O' → IsCoherentIdeal O' J → IsCosupportedIn O' J (pullback F.X F.π) →
    (∀ (Ach : Subalgebra k K) (L : Finset (Fin jj → ℤ)) (fl : (Fin jj → ℤ) → K) (P : UntiltPoint V k K t) (w : LocalSeminorm k K)
        (g : Fin jj → (UntiltField V P.ξ)ˣ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → F.G.IsHomogeneous Ach → spec Ach ⊆ O' → (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ F.G.pc l) →
      (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) → P.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) →
      (∀ k', untiltFieldNorm V P.ξ ((g k' : UntiltField V P.ξ) - 1) < 1) →
      ∀ hR : ∀ l ∈ L, fl l ∈ P.R,
        (untiltFieldNorm V P.ξ (∑ l ∈ L.attach, ((∏ k', g k' ^ l.1 k' : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) *
            P.η ⟨fl l.1, hR l.1 l.2⟩) : ℝ) ≤ idealNorm O' J w) →
    F.G.IsHomogeneousIdeal O' (fun R => idealIntegralClosure R (J R))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
