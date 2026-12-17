import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroTorsorDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def IdealGeneratedByRootsOfWeightZero : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R' ∈ F'.X, ∃ S : Set K', S.Finite ∧ S.Nonempty ∧ S ⊆ R' ∧ Jp R' = spanIn R' S ∧
    ∀ s ∈ S, ∃ f ∈ weightZeroPowIdeal F'.X Jp r (comapBase (K := K) R'), ∃ e : K', IsUnitIn R' e ∧ algebraMap K K' f = s ^ r * e

def WeightZeroIdealLocallyHomogeneouslyGenerated : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K)
  (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  TorsorDescentHypotheses F W V' Nn Dd r T F' Jp → ∀ R ∈ V', ∃ A S, IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ V' ∧ S.Finite ∧
    IsGeneratedOn A (weightZeroPowIdeal F'.X Jp r) S ∧ (∀ f ∈ S, IsHomogeneous F.G f) ∧ ∃ f ∈ S, f ≠ 0

def GradingWeightZeroMemRange : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (j : ℕ) (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) (T : K'), Transcendental K T →
  IntermediateField.adjoin K {T} = ⊤ → (∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) →
  T ∈ G'.pc (Fin.snoc 0 1) → ∀ l x, x ∈ G'.pc (Fin.snoc l 0) → ∃ f : K, algebraMap K K' f = x

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
