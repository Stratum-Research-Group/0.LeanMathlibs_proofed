import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupCompSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.CompositeBlowupHypotheses {X W₁ W₂ : Scheme.{u}} (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) : Prop :=
  IsNoetherian X ∧ IsReduced X ∧ IsProper π₁ ∧ IsNowhereDense (I.support : Set X) ∧
    IsNowhereDense (J.support : Set W₁) ∧
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) ∧
    (J.support : Set W₁) ⊆ (I.comap π₁).support ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackIsEffectiveCartierEventually : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.CompositeBlowupHypotheses π₁ π₂ I J → ∃ d₀ : ℕ, ∀ d ≥ d₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap (π₂ ≫ π₁))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.MapToBlowupFiniteEventually : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.CompositeBlowupHypotheses π₁ π₂ I J → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (B : Scheme.{u}) (b : B ⟶ X) (ν : W₂ ⟶ B),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d) → ν ≫ b = π₂ ≫ π₁ → IsFinite ν

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.BlowupMapIsoOverDenseOpen : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.CompositeBlowupHypotheses π₁ π₂ I J → ∀ (d : ℕ) (B : Scheme.{u}) (b : B ⟶ X) (ν : W₂ ⟶ B),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d) → ν ≫ b = π₂ ≫ π₁ →
      ∃ U : B.Opens, Dense (U : Set B) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : W₂.Opens) : Set W₂)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.normalizedBlowupComp_of_pullback_finite_dense (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackIsEffectiveCartierEventually.{u}) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.MapToBlowupFiniteEventually.{u}) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.BlowupMapIsoOverDenseOpen.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComp.{u} := by
  intro X W₁ W₂ _ _ π₁ π₂ _ I J hI hJ hnorm hsupp h₁ h₂
  have hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.CompositeBlowupHypotheses π₁ π₂ I J := ⟨inferInstance, inferInstance, inferInstance, hI, hJ, hnorm, hsupp, h₁, h₂⟩
  obtain ⟨d₁, hd₁⟩ := hE X W₁ W₂ π₁ π₂ I J hS
  obtain ⟨d₂, hd₂⟩ := hF X W₁ W₂ π₁ π₂ I J hS
  refine ⟨max d₁ d₂, fun d hd => ?_⟩
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d)
  have hc : _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap (π₂ ≫ π₁)) := hd₁ d (le_of_max_le_left hd)
  let ν : W₂ ⟶ B := hb.lift (π₂ ≫ π₁) hc
  have hν : ν ≫ b = π₂ ≫ π₁ := hb.lift_comp (π₂ ≫ π₁) hc
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d) := hb
  obtain ⟨-, -, -, -, -, -, hN, -⟩ := h₂
  obtain ⟨U, hU, hiso, hpre⟩ := hD X W₁ W₂ π₁ π₂ I J hS d B b ν hb' hν
  exact ⟨B, b, ν, hb', hν, hd₂ d (le_of_max_le_right hd) B b ν hb' hν, hN, U, hU, hiso, hpre⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupCompSupplement
