import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def weightZeroPowIdeal (X' : PointSpace k K') (Jp : IdealSheaf k K') (r : ℕ) : IdealSheaf k K := fun R =>
  {f | f ∈ R ∧ ∀ R' ∈ X', R ≤ comapBase R' → algebraMap K K' f ∈ idealPow Jp r R'}

def TorsorDescentHypotheses {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K) (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K')
    (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K') : Prop :=
  F.IsBlowupModel W ∧ IsOpenSubspace V' W ∧ V'.Nonempty ∧ F.G.IsCoveredByHomogeneousCharts V' ∧ 0 < r ∧ RadiusTorsorHypotheses F V' Nn Dd ∧
    IsRadiusTorsorFrame F V' Nn Dd r T F' ∧ F'.IsAdmissibleIdeal F'.X Jp
end

variable (k : Type u) [CommRing k]

def WeightZeroIdealIsAdmissible : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → F.IsAdmissibleIdeal V' (weightZeroPowIdeal F'.X Jp r)

def WeightZeroIdealNormEqPow : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp →
  ∀ w' ∈ F'.tube F'.X, ∀ w : LocalSeminorm k K, w'.RestrictsTo w → idealNorm V' (weightZeroPowIdeal F'.X Jp r) w = idealNorm F'.X Jp w' ^ r

def TorsorBlowupComapMem : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R' ∈ normalizedBlowup F'.X Jp, comapBase (K := K) R' ∈ normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r)

def TorsorBlowupComapSurjective : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R ∈ normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r), ∃ R' ∈ normalizedBlowup F'.X Jp, comapBase (K := K) R' = R

def QuotientOpenOfHomogeneousOpen : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ O' : PointSpace k K', IsOpenSubspace O' (normalizedBlowup F'.X Jp) → F'.G.IsCoveredByHomogeneousCharts O' →
    IsOpenSubspace (torusQuotient (K := K) O') (torusQuotient (K := K) (normalizedBlowup F'.X Jp))

def MemOfComapEqOfHomogeneousOpen : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ O' : PointSpace k K', IsOpenSubspace O' (normalizedBlowup F'.X Jp) → F'.G.IsCoveredByHomogeneousCharts O' →
    ∀ R'' ∈ normalizedBlowup F'.X Jp, ∀ R' ∈ O', comapBase (K := K) R'' = comapBase (K := K) R' → R'' ∈ O'

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
