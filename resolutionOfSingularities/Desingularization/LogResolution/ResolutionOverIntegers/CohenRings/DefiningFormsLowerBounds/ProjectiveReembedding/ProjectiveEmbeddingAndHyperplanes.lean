import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def MemRadicalOfNonUnitAtGeneralizations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π : IdealSheaf Λ K) (R : Subalgebra Λ K) (f : K),
    IsNormalVariety X → IsCoherentIdeal X π → R ∈ X → f ∈ R →
    (∀ R' ∈ X, R ≤ R' → (1 : K) ∉ π R' → f ∈ nonUnitsIn R') → f ∈ radicalIn R (π R)

def ExistsHomogeneousFormInBoundaryUnitAt : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) (N : ℕ) (s : Fin (N + 1) → K),
    (∀ a, s a ≠ 0) → IsOpenSubspace F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := Λ) s) → ∀ u ∈ F.X, (1 : K) ∈ F.π u →
    ∃ d : ℕ, 0 < d ∧ ∃ G : MvPolynomial (Fin (N + 1)) Λ, G.IsHomogeneous d ∧
      (∀ b, ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s b ≤ R → MvPolynomial.aeval (fun i => s i / s b) G ∈ F.π R) ∧
      ∀ b, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s b ≤ u → IsUnitIn u (MvPolynomial.aeval (fun i => s i / s b) G)

def ExistsVeroneseReembeddingWithForm : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (N : ℕ) (s : Fin (N + 1) → K) (d : ℕ)
    (G : MvPolynomial (Fin (N + 1)) Λ), 0 < d → G.IsHomogeneous d → (∀ a, s a ≠ 0) →
    IsOpenSubspace X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := Λ) s) → MvPolynomial.aeval s G ≠ 0 →
    ∃ (N' : ℕ) (s' : Fin (N' + 1) → K), (∀ a, s' a ≠ 0) ∧ IsOpenSubspace X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := Λ) s') ∧
      ∀ a, ∀ R ∈ X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s' a ≤ R → ∃ b, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s b ≤ R ∧ ∃ c : K, IsUnitIn R c ∧
        s' (Fin.last N') / s' a = MvPolynomial.aeval (fun i => s i / s b) G * c

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
