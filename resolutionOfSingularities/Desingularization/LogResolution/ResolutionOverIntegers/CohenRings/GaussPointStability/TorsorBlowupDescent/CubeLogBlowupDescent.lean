import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def TorsorBlowupDescendsToLogBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Vp : PointSpace Λ K') (mp : IdealSheaf Λ K'),
  F.IsBlowupModel W → IsOpenSubspace Vt W → Vt.Nonempty → F.G.IsCoveredByHomogeneousCharts Vt → (∀ R ∈ Vt, IsLogRegularPrincipal (pullback F.X F.π) R) → 0 < r →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F.toEquivariantBoundaryVariety Vt Nn Dd → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F.toEquivariantBoundaryVariety Vt Nn Dd r T F' →
  IsCoherentIdeal F'.X mp → F'.G.IsHomogeneousIdeal F'.X mp → (∀ R' ∈ F'.X, IsMonomialIdealAt F'.π mp R') →
  IsOpenSubspace Vp (normalizedBlowup F'.X mp) → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ l : ℤ, ∀ R' ∈ Vp, IsMonomialIdealAt (pullback F'.X F'.π) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal F'.G l) R') ∧
  IsLogBlowup (pullback F'.X F'.π) Vp (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)) ∧
  ∃ mi A, IsCoherentIdeal Vt mi ∧ F.G.IsHomogeneousIdeal Vt mi ∧ (∀ R ∈ Vt, IsMonomialIdealAt (pullback F.X F.π) mi R) ∧ IsOpenSubspace A (normalizedBlowup Vt mi) ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)) = A

def CubeLogBlowupDescends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (μ : K')
  (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (I : IdealSheaf Λ K) (U : PointSpace Λ K) (mq : RationalPowerRatio F.toEquivariantBoundaryVariety) (mm0 mm : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame F.toEquivariantBoundaryVariety 1 μ F' → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F.toEquivariantBoundaryVariety I U →
  (∀ R ∈ U, (∃ m₁ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow mq.num.J mq.den.D) R = spanIn R {m₁}) ∧
    ∃ m₂ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow mq.den.J mq.num.D) R = spanIn R {m₂}) →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (cube U (pullback F.X F.π) 1 μ) mm0 →
  (∀ R' ∈ normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0, IsPrincipalAt (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.levelIdeal F.toEquivariantBoundaryVariety mq μ) R' ∧ IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R') →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm →
  ∃ m' : IdealSheaf Λ K, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F.toEquivariantBoundaryVariety U m' ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.unitLocus F.toEquivariantBoundaryVariety (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) mq μ)
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G (mq.num.D * mq.den.D))) ⊆ normalizedBlowup U m'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
