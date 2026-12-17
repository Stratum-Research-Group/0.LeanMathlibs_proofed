import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceCubeGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeWeightIdealBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {e m : ℕ}

def TorusDescentHypothesesOnUnitLocus (red : k →+* κ) (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b : StableRationalIdeal V t B T i) (W0 : PointSpace k (T.Kf (i+1))), IsRegularEquivariantCubeOpen V t T i W0 →
    (levelUnitLocus T i a b W0).Nonempty →
    ∃ Wp : PointSpace k (T.Kf (i+1)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V B.F B.N i (T.X' i) (T.X' (i+1)) (idealPow a.J b.D)
      (idealPow b.J a.D) (a.D * b.D) (T.μ i) Wp (levelUnitLocus T i a b W0)
end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def TorusDescentHypothesesOnUnitLocusForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → TorusDescentHypothesesOnUnitLocus red s t φ V B T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
