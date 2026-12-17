import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroTorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def ComapBaseMemOfTorsorPoint : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R0 ∈ F'.X, comapBase (K := K) R0 ∈ V'

def ComapBaseMemSpecOfTorsorChart : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ (A : Subalgebra k K) (m₁ m₂ : K), IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂ →
    ∀ R0 ∈ spec (radiusTorsorChart A m₁ m₂ r T), comapBase (K := K) R0 ∈ spec A

def ExistsValuationOverBlowupPoint : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ P ∈ normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r), ∃ O' : Subalgebra k K', IsValuationSubalgebra O' ∧
    (∃ R0 ∈ F'.X, Dominates O' R0) ∧ Dominates (comapBase (K := K) O') P

def ExistsHomogeneousUnitOnFiber : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R' ∈ normalizedBlowup F'.X Jp, ∃ u : K', ∃ du : Fin (j + 1) → ℤ, u ∈ F'.G.pc du ∧
    du (Fin.last j) = r ∧ ∀ R'' ∈ normalizedBlowup F'.X Jp, comapBase (K := K) R'' = comapBase (K := K) R' → IsUnitIn R'' u

def TorsorWeightZeroMemRange : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ (l : Fin (j + 1) → ℤ) (x : K'), x ∈ F'.G.pc l → l (Fin.last j) = 0 →
    ∃ c : K, x = algebraMap K K' c

def QuotientOfHomogeneousChartIsChart : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ (B : Subalgebra k K') (u : K') (du : Fin (j + 1) → ℤ), IsNormalAffineChart B → F'.G.IsHomogeneous B →
    IsUnitIn B u → u ∈ F'.G.pc du → 0 < du (Fin.last j) →
    IsNormalAffineChart (comapBase (K := K) B) ∧ torusQuotient (K := K) (spec B) = spec (comapBase (K := K) B)

def WeightZeroIdealPrincipalOnBlowup : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R' ∈ normalizedBlowup F'.X Jp, ∀ R ∈ V', Dominates (comapBase (K := K) R') R →
    ∃ g : K, spanIn (comapBase (K := K) R') (weightZeroPowIdeal F'.X Jp r R) = spanIn (comapBase (K := K) R') {g}

def ExistsLocalLiftOverBlowupPoint : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ P ∈ normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r), ∀ O' : Subalgebra k K', IsValuationSubalgebra O' →
    (∃ R0 ∈ F'.X, Dominates O' R0) → Dominates (comapBase (K := K) O') P →
    ∃ Q : Subalgebra k K', IsLocalSubalgebra Q ∧ IsNormal Q ∧ Dominates O' Q ∧ comapBase (K := K) Q = P ∧ ∃ R0 ∈ F'.X, Dominates Q R0

def IdealPrincipalOfComapMemBlowup : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ Q : Subalgebra k K', IsLocalSubalgebra Q → IsNormal Q → ∀ R0 ∈ F'.X, Dominates Q R0 →
    comapBase (K := K) Q ∈ normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r) → ∃ g : K', spanIn Q (Jp R0) = spanIn Q {g}

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
