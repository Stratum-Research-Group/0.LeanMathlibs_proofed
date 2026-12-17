import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (a : Fin (N + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => s i / s a)

def projectiveClosure {N : ℕ} (s : Fin (N + 1) → K) : PointSpace k K :=
  ⋃ a, spec (projectiveChart (k := k) s a)

def IsQuasiProjective (X : PointSpace k K) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → K), (∀ a, s a ≠ 0) ∧ IsOpenSubspace X (projectiveClosure (k := k) s)

def LogPrincipalization {j : ℕ} (F : EquivariantBoundaryVariety k K j) {l : ℕ} (I : Fin l → IdealSheaf k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ ∀ R ∈ normalizedBlowup F.X J, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ ∀ i, IsPrincipalAt (pullback F.X (I i)) R

def LogPrincipalizationNearBoundary {j : ℕ} (F : EquivariantBoundaryVariety k K j) {l : ℕ} (I : Fin l → IdealSheaf k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ ∀ R ∈ normalizedBlowup F.X J,
    ((1 : K) ∉ pullback F.X F.π R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧ ∀ i, IsPrincipalAt (pullback F.X (I i)) R

def HasStructureNearEveryPoint {j : ℕ} (F : EquivariantBoundaryVariety k K j) : Prop := ∀ w ∈ F.normSphere, ∃ σ : SncModelStructure F, σ.TubeIsNhd {w}

def IdealsCosupportedInBoundary {j : ℕ} (F : EquivariantBoundaryVariety k K j) {l : ℕ} (I : Fin l → IdealSheaf k K) : Prop :=
  ∀ i, IsCoherentIdeal F.X (I i) ∧ IsCosupportedIn F.X (I i) F.π
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
