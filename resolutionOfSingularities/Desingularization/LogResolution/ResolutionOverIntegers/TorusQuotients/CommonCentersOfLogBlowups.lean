import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
def IsRegularInvariantOpenOfModel {j : ℕ} (F : EquivariantBoundaryVariety k K j) (I : IdealSheaf k K) (V : PointSpace k K) : Prop :=
  F.IsAdmissibleIdeal F.X I ∧ IsOpenSubspace V (normalizedBlowup F.X I) ∧ V.Nonempty ∧ F.G.IsCoveredByHomogeneousCharts V ∧ ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R
def IsInvariantMonomialIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (m : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V m ∧ F.G.IsHomogeneousIdeal V m ∧ ∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R
def IsCommonOpen {j : ℕ} (F : EquivariantBoundaryVariety k K j) (Y₁ Y₂ : PointSpace k K) : Prop :=
  IsOpenSubspace (Y₁ ∩ Y₂) Y₁ ∧ IsOpenSubspace (Y₁ ∩ Y₂) Y₂ ∧ F.G.IsCoveredByHomogeneousCharts (Y₁ ∩ Y₂)
noncomputable def monomialHullPullback {j : ℕ} (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) : IdealSheaf k K := monomialHull (pullback F.X F.π) (pullback F.X J)
end

variable (k : Type u) [CommRing k]

def BlowupOfInvariantOpenIsOpenInModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (I : IdealSheaf k K) (V : PointSpace k K) (m : IdealSheaf k K), F.IsAdmissibleIdeal F.X I → IsOpenSubspace V (normalizedBlowup F.X I) → V.Nonempty →
  F.G.IsCoveredByHomogeneousCharts V → F.IsAdmissibleIdeal V m → ∃ I', F.IsAdmissibleIdeal F.X I' ∧ IsOpenSubspace (normalizedBlowup V m) (normalizedBlowup F.X I')

def BlowupIntersectionIsCommonOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (I₁ I₂ : IdealSheaf k K) (V₁ V₂ : PointSpace k K) (m₁ m₂ : IdealSheaf k K),
  F.IsAdmissibleIdeal F.X I₁ → IsOpenSubspace V₁ (normalizedBlowup F.X I₁) → F.G.IsCoveredByHomogeneousCharts V₁ → F.IsAdmissibleIdeal V₁ m₁ →
  F.IsAdmissibleIdeal F.X I₂ → IsOpenSubspace V₂ (normalizedBlowup F.X I₂) → F.G.IsCoveredByHomogeneousCharts V₂ → F.IsAdmissibleIdeal V₂ m₂ →
  IsCommonOpen F (normalizedBlowup V₁ m₁) (normalizedBlowup V₂ m₂)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
def IsMonomiallyBoundedOn {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K) : Prop :=
  ∃ R ∈ V, IsLogRegular (pullback F.X F.π) R ∧ w.IsCentredAt R ∧ ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R ∧
    pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w
end

def PrincipalAtCenterOfMonomialHullBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (I : IdealSheaf k K) (V : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K), IsRegularInvariantOpenOfModel F I V → F.IsAdmissibleIdeal F.X J → w ∈ F.normSphere → w ∈ F.tube V →
  IsMonomiallyBoundedOn F V J w → ∃ R ∈ normalizedBlowup V (monomialHullPullback F J), w.IsCentredAt R ∧ IsPrincipalAt (pullback F.X J) R

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
