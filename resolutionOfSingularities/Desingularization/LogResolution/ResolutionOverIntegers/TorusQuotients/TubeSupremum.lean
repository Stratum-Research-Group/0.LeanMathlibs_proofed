import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (k : Type u) [CommRing k]

def ExistsAdmissibleIdealOfLocalRootNorm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj)
  (G : LocalSeminorm k K → ℝ) (J : IdealSheaf k K) (d : ℕ), 0 < d → IsCoherentIdeal F.X J → IsCosupportedIn F.X J (pullback F.X F.π) →
  (∀ w ∈ TiltPolydisc.boundaryTube F F.X, 0 < G w) → (∀ w ∈ TiltPolydisc.boundaryTube F F.X, G w ^ d = idealNorm F.X J w) →
  (∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ Ach, IsNormalAffineChart Ach ∧ F.G.IsHomogeneous Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ F.X ∧
    ∃ (d' : ℕ) (T : Finset K), 0 < d' ∧ (∀ f ∈ T, f ∈ Ach ∧ ∃ e, f ∈ F.G.pc e) ∧
      ∀ w ∈ TiltPolydisc.boundaryTube F (spec Ach), G w ^ d' = ⨆ f ∈ T, w.v f) →
  ∃ (e : ℕ) (J' : IdealSheaf k K), 0 < e ∧ F.IsAdmissibleIdeal F.X J' ∧ ∀ w ∈ TiltPolydisc.boundaryTube F F.X, G w ^ e = idealNorm F.X J' w

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
