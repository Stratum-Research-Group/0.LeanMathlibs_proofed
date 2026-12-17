import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarSubdivisionDescription
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

def ExistsBlowupShrinkingNonSimplicialStrata (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K),
  IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) → (minNonSimplicialStrata V (pullback X π₀)).Nonempty →
  ∃ J, IsCoherentIdeal V J ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) ∧ IsGoodLogSetting X π₀ (normalizedBlowup V J) ∧
    minNonSimplicialStrata (normalizedBlowup V J) (pullback X π₀) ⊂ minNonSimplicialStrata V (pullback X π₀) ∧ ∀ R ∈ V, IsSncAt (pullback X π₀) R → (1 : K) ∈ J R

def ExistsBlowupDecreasingMultiplicityMeasure (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K),
  IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  (∀ R ∈ V, IsSimplicial V (pullback X π₀) R) → (∃ R ∈ V, ¬ IsSncAt (pullback X π₀) R) →
  ∃ J, IsCoherentIdeal V J ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) ∧ IsGoodLogSetting X π₀ (normalizedBlowup V J) ∧
    (∀ R ∈ normalizedBlowup V J, IsSimplicial (normalizedBlowup V J) (pullback X π₀) R) ∧ multiplicityMeasure (normalizedBlowup V J) (pullback X π₀) < multiplicityMeasure V (pullback X π₀) ∧
    ∀ R ∈ V, IsSncAt (pullback X π₀) R → (1 : K) ∈ J R

def ToricResolutionPrincipalization (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (Js : List (IdealSheaf Λ K)), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  (∀ J ∈ Js, IsCoherentIdeal V J ∧ ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSncAt (pullback X π₀) R ∧ ∀ J ∈ Js, IsPrincipalAt (pullback V J) R) ∧
    ∀ R ∈ V, IsSncAt (pullback X π₀) R → (∀ J ∈ Js, IsPrincipalAt J R) → R ∈ V'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
