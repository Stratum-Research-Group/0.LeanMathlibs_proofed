import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RegularLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

def MonomialHullContainedInDominatingSpan : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W V : PointSpace Λ K) (m : IdealSheaf Λ K) (R R' : Subalgebra Λ K) (C : LogCoordinates R (pullback F.X F.π R)) (f : K) (N : Set K),
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R₀ ∈ V, IsSncAt (pullback F.X F.π) R₀) → IsCoherentIdeal V m →
  (∀ R₀ ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R₀) → R ∈ V → IsPositiveOrthant C → R' ∈ normalizedBlowup V m → Dominates R' R → f ∈ R →
  N ⊆ boundaryMonoid (pullback F.X F.π) R' → f ∈ spanIn R' N → monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) ⊆ spanIn R' N

def MonomialBoundDescendsFromLogRegularBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W V : PointSpace Λ K) (m J : IdealSheaf Λ K) (w : LocalSeminorm Λ K), F.IsBlowupModel W → IsOpenSubspace V W →
  (∀ R ∈ V, IsLogRegularPrincipal (pullback F.X F.π) R) → IsCoherentIdeal V m → (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) →
  F.IsAdmissibleIdeal F.X J → w ∈ F.normSphere → w ∈ F.tube V → IsMonomiallyBoundedOn F (normalizedBlowup V m) J w → IsMonomiallyBoundedOn F V J w

def MonomialBoundOfPrincipalHull : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (Is It : IdealSheaf Λ K) (Vs Vt : PointSpace Λ K) (w : LocalSeminorm Λ K) (T : Subalgebra Λ K), IsRegularInvariantOpenOfModel F Is Vs → IsRegularInvariantOpenOfModel F It Vt →
  w ∈ F.normSphere → w ∈ F.tube Vs → w ∈ F.tube Vt → T ∈ normalizedBlowup Vs (monomialHullPullback F It) → w.IsCentredAt T → IsPrincipalAt (pullback F.X It) T →
  ∀ J, F.IsAdmissibleIdeal F.X J → IsMonomiallyBoundedOn F Vt J w → IsMonomiallyBoundedOn F Vs J w

def MonomialBoundDescendsFromBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (I : IdealSheaf Λ K) (V : PointSpace Λ K) (m J : IdealSheaf Λ K) (w : LocalSeminorm Λ K), IsRegularInvariantOpenOfModel F I V → IsInvariantMonomialIdeal F V m → F.IsAdmissibleIdeal F.X J →
  w ∈ F.normSphere → w ∈ F.tube V → IsMonomiallyBoundedOn F (normalizedBlowup V m) J w → IsMonomiallyBoundedOn F V J w

def MonomialBoundOnBlowupOfPrincipal : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (I : IdealSheaf Λ K) (V : PointSpace Λ K) (m J : IdealSheaf Λ K) (w : LocalSeminorm Λ K) (T : Subalgebra Λ K), IsRegularInvariantOpenOfModel F I V → IsInvariantMonomialIdeal F V m →
  F.IsAdmissibleIdeal F.X J → w ∈ F.normSphere → T ∈ normalizedBlowup V m → w.IsCentredAt T → IsPrincipalAt (pullback F.X J) T → IsMonomiallyBoundedOn F (normalizedBlowup V m) J w

def PrincipalCentersDominate : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (Is It Is1 It1 : IdealSheaf Λ K) (Vs Vt : PointSpace Λ K), IsRegularInvariantOpenOfModel F Is Vs → IsRegularInvariantOpenOfModel F It Vt →
  F.IsAdmissibleIdeal F.X Is1 → IsOpenSubspace (normalizedBlowup Vs (monomialHullPullback F It)) (normalizedBlowup F.X Is1) →
  F.IsAdmissibleIdeal F.X It1 → IsOpenSubspace (normalizedBlowup Vt (monomialHullPullback F Is)) (normalizedBlowup F.X It1) →
  ∀ w ∈ F.normSphere, w ∈ F.tube Vs → w ∈ F.tube Vt → ∀ Ts Tt Ss St : Subalgebra Λ K,
  Ts ∈ normalizedBlowup Vs (monomialHullPullback F It) → w.IsCentredAt Ts → IsPrincipalAt (pullback F.X It) Ts →
  Tt ∈ normalizedBlowup Vt (monomialHullPullback F Is) → w.IsCentredAt Tt → IsPrincipalAt (pullback F.X Is) Tt →
  Ss ∈ normalizedBlowup Vs (monomialHullPullback F It1) → w.IsCentredAt Ss → IsPrincipalAt (pullback F.X It1) Ss →
  St ∈ normalizedBlowup Vt (monomialHullPullback F Is1) → w.IsCentredAt St → IsPrincipalAt (pullback F.X Is1) St → Dominates Ss St

def ExistsCommonCenterOfHullBlowups : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (Is It Is1 It1 : IdealSheaf Λ K) (Vs Vt : PointSpace Λ K), IsRegularInvariantOpenOfModel F Is Vs → IsRegularInvariantOpenOfModel F It Vt →
  F.IsAdmissibleIdeal F.X Is1 → IsOpenSubspace (normalizedBlowup Vs (monomialHullPullback F It)) (normalizedBlowup F.X Is1) →
  F.IsAdmissibleIdeal F.X It1 → IsOpenSubspace (normalizedBlowup Vt (monomialHullPullback F Is)) (normalizedBlowup F.X It1) →
  ∀ w ∈ F.normSphere, w ∈ F.tube Vs → w ∈ F.tube Vt → IsDominatedByMonomials F Is It w → IsDominatedByMonomials F It Is w →
    ∃ R ∈ normalizedBlowup Vs (monomialHullPullback F It1) ∩ normalizedBlowup Vt (monomialHullPullback F Is1), w.IsCentredAt R

def ExistsSncBlowupsRefiningCommonOpens : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (m : ℕ) (I : Fin (m + 1) → IdealSheaf Λ K) (Vs : Fin (m + 1) → PointSpace Λ K) (a b : Fin (m + 1) → IdealSheaf Λ K),
  (∀ l, IsRegularInvariantOpenOfModel F (I l) (Vs l)) →
  (∀ l, IsInvariantMonomialIdeal F (Vs 0) (a l) ∧ IsInvariantMonomialIdeal F (Vs l) (b l) ∧ IsCommonOpen F (normalizedBlowup (Vs 0) (a l)) (normalizedBlowup (Vs l) (b l))) →
  ∃ Vst : Fin (m + 1) → PointSpace Λ K,
    (∀ l, ∃ mm, IsInvariantMonomialIdeal F (Vs l) mm ∧ Vst l = normalizedBlowup (Vs l) mm ∧ ∀ R ∈ Vst l, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧
    ∀ l, ∀ w ∈ F.normSphere, w ∈ F.tube (Vs 0) → w ∈ F.tube (Vs l) →
      (∃ R ∈ normalizedBlowup (Vs 0) (a l) ∩ normalizedBlowup (Vs l) (b l), w.IsCentredAt R) → ∃ R ∈ Vst 0 ∩ Vst l, w.IsCentredAt R

def ExistsRegularLogBlowupPairWithCommonCenter : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (I₀ I₁ : IdealSheaf Λ K) (V₀ V₁ : PointSpace Λ K) (a b : IdealSheaf Λ K) (Y : PointSpace Λ K),
  IsRegularInvariantOpenOfModel F I₀ V₀ → IsRegularInvariantOpenOfModel F I₁ V₁ → IsInvariantMonomialIdeal F V₀ a → IsInvariantMonomialIdeal F V₁ b → IsCommonOpen F (normalizedBlowup V₀ a) (normalizedBlowup V₁ b) → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup.IsLogBlowup F V₀ Y →
  ∃ Y₀ Y₁, IsRegularLogBlowup F V₀ Y₀ ∧ DominatesSpace Y₀ Y ∧ IsRegularLogBlowup F V₁ Y₁ ∧
    ∀ w ∈ F.normSphere, w ∈ F.tube V₀ → w ∈ F.tube V₁ → (∃ R ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, w.IsCentredAt R) → ∃ R ∈ Y₀ ∩ Y₁, w.IsCentredAt R

def CommonCenterTransfersToDominatingLogBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (I₀ I₁ : IdealSheaf Λ K) (V₀ V₁ Y₀ Y₁ Y : PointSpace Λ K),
  IsRegularInvariantOpenOfModel F I₀ V₀ → IsRegularInvariantOpenOfModel F I₁ V₁ → IsRegularLogBlowup F V₀ Y₀ → IsRegularLogBlowup F V₁ Y₁ → IsRegularLogBlowup F V₀ Y → DominatesSpace Y Y₀ →
  ∃ Y', IsRegularLogBlowup F V₁ Y' ∧
    ∀ w ∈ F.normSphere, w ∈ F.tube V₀ → w ∈ F.tube V₁ → (∃ R ∈ Y₀ ∩ Y₁, w.IsCentredAt R) → ∃ R ∈ Y ∩ Y', w.IsCentredAt R

def MonomialIdealExtendsFromOpen : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (σ : SncModelStructure F) (V₀ : PointSpace Λ K) (m₀ : IdealSheaf Λ K), IsOpenSubspace V₀ σ.V → V₀.Nonempty → F.G.IsCoveredByHomogeneousCharts V₀ →
  IsCoherentIdeal V₀ m₀ → F.G.IsHomogeneousIdeal V₀ m₀ → (∀ R ∈ V₀, IsMonomialIdealAt (pullback F.X F.π) m₀ R) →
  (∀ R ∈ normalizedBlowup V₀ m₀, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
  ∃ m, IsCoherentIdeal σ.V m ∧ F.G.IsHomogeneousIdeal σ.V m ∧ (∀ R ∈ σ.V, IsMonomialIdealAt (pullback F.X F.π) m R) ∧
    (∀ R ∈ normalizedBlowup σ.V m, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧
    {R | R ∈ normalizedBlowup σ.V m ∧ ∃ R₀ ∈ V₀, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R₀} = normalizedBlowup V₀ m₀

def ExistsSncBlowupsCentringDominatedPoints : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (m : ℕ) (I : Fin (m + 1) → IdealSheaf Λ K) (Vs : Fin (m + 1) → PointSpace Λ K),
  (∀ l, F.IsAdmissibleIdeal F.X (I l) ∧ IsOpenSubspace (Vs l) (normalizedBlowup F.X (I l)) ∧ (Vs l).Nonempty ∧ F.G.IsCoveredByHomogeneousCharts (Vs l) ∧
    ∀ R ∈ Vs l, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
  ∃ Vst : Fin (m + 1) → PointSpace Λ K,
    (∀ l, ∃ mm, IsCoherentIdeal (Vs l) mm ∧ F.G.IsHomogeneousIdeal (Vs l) mm ∧ (∀ R ∈ Vs l, IsMonomialIdealAt (pullback F.X F.π) mm R) ∧
      Vst l = normalizedBlowup (Vs l) mm ∧ ∀ R ∈ Vst l, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧
    (∀ l, IsOpenSubspace (Vst 0 ∩ Vst l) (Vst 0) ∧ IsOpenSubspace (Vst 0 ∩ Vst l) (Vst l) ∧ F.G.IsCoveredByHomogeneousCharts (Vst 0 ∩ Vst l)) ∧
    ∀ l, ∀ w ∈ F.normSphere, w ∈ F.tube (Vs 0) → w ∈ F.tube (Vs l) → IsDominatedByMonomials F (I 0) (I l) w → IsDominatedByMonomials F (I l) (I 0) w →
      ∃ R ∈ Vst 0 ∩ Vst l, w.IsCentredAt R

def ExistsCommonPrincipalCenterOfGermAxioms : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0), BoundaryContainsParameters F t →
  NormSphereGermAxioms F → (∀ R ∈ F.X, IsPrincipalAt F.π R) → IdealGluing.ExistsModelsWithCommonPrincipalCenter F

def GluedSumIdealAgreesOfPrincipalBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0), BoundaryContainsParameters F t →
  (∀ R ∈ F.X, IsPrincipalAt F.π R) → IdealGluing.GluedSumIdealAgreesWithModels F

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
