import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.CubeLogBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def WeightIdealMonomialOnTorsorBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F.toEquivariantBoundaryVariety W Vt Nn Dd r T F' mp →
  ∀ (l : ℤ), ∀ R' ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal F'.G l) R'

def TorsorBlowupHasLocalToricForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F.toEquivariantBoundaryVariety W Vt Nn Dd r T F' mp →
  ∀ R' ∈ normalizedBlowup F'.X mp, (1 : K') ∉ pullback F'.X F'.π R' → ∃ R₀ ∈ Vt, mapToExtensionField (K' := K') R₀ ≤ R' ∧ T ∈ R' ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsLocalToricForm (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' boundaryMonoid (pullback F.X F.π) R₀ ∪ {T}) (pullback F'.X F'.π) R'

def MonomialEqUnitMulHomogeneous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W V : PointSpace Λ K),
  F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, IsLogRegularPrincipal (pullback F.X F.π) R) →
  ∀ R ∈ V, ∀ mo ∈ boundaryMonoid (pullback F.X F.π) R, ∃ u h : K, IsUnitIn R u ∧ (∃ d, h ∈ F.G.pc d) ∧ mo = u * h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
