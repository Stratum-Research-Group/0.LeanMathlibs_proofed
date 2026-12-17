import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Composition

noncomputable abbrev composedIdeal {X W₁ : Scheme.{u}} (π₁ : W₁ ⟶ X) (I : X.IdealSheafData) (J : W₁.IdealSheafData)
    (d : ℕ) : X.IdealSheafData :=
  Scheme.Hom.ker (((I.comap π₁) ^ d * J).subschemeι ≫ π₁)

def ComposableNormalizedBlowups {X W₁ W₂ : Scheme.{u}} (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) : Prop :=
  IsNoetherian X ∧ IsReduced X ∧ IsProper π₁ ∧ IsNowhereDense (I.support : Set X) ∧
    IsNowhereDense (J.support : Set W₁) ∧
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) ∧
    (J.support : Set W₁) ⊆ (I.comap π₁).support ∧ Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π₁ I ∧ Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π₂ J

def CompositionEffectiveCartier : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    ComposableNormalizedBlowups π₁ π₂ I J → ∃ d₀ : ℕ, ∀ d ≥ d₀, Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((composedIdeal π₁ I J d).comap (π₂ ≫ π₁))

def CompositionFinite : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    ComposableNormalizedBlowups π₁ π₂ I J → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (B : Scheme.{u}) (b : B ⟶ X) (ν : W₂ ⟶ B),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b (composedIdeal π₁ I J d) → ν ≫ b = π₂ ≫ π₁ → IsFinite ν

def CompositionDense : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    ComposableNormalizedBlowups π₁ π₂ I J → ∀ (d : ℕ) (B : Scheme.{u}) (b : B ⟶ X) (ν : W₂ ⟶ B),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b (composedIdeal π₁ I J d) → ν ≫ b = π₂ ≫ π₁ →
      ∃ U : B.Opens, Dense (U : Set B) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : W₂.Opens) : Set W₂)

theorem normalizedBlowup_comp_of (hE : CompositionEffectiveCartier.{u}) (hF : CompositionFinite.{u}) (hD : CompositionDense.{u}) : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupComp.{u} := by
  intro X W₁ W₂ _ _ π₁ π₂ _ I J hI hJ hN hsub h₁ h₂
  have hC : ComposableNormalizedBlowups π₁ π₂ I J :=
    ⟨inferInstance, inferInstance, inferInstance, hI, hJ, hN, hsub, h₁, h₂⟩
  obtain ⟨d₁, hd₁⟩ := hE X W₁ W₂ π₁ π₂ I J hC
  obtain ⟨d₂, hd₂⟩ := hF X W₁ W₂ π₁ π₂ I J hC
  refine ⟨max d₁ d₂, fun d hd => ?_⟩
  obtain ⟨B, b, hb⟩ :=
    Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X (composedIdeal π₁ I J d)
  have hb' : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b
      (composedIdeal π₁ I J d) := hb
  obtain ⟨ν, hν, -⟩ := hb'.2 W₂ (π₂ ≫ π₁) (hd₁ d (le_of_max_le_left hd))
  obtain ⟨U, hU, hiso, hpre⟩ := hD X W₁ W₂ π₁ π₂ I J hC d B b ν hb' hν
  obtain ⟨-, -, -, -, -, -, hW₂, -⟩ := h₂
  exact ⟨B, b, ν, hb', hν, hd₂ d (le_of_max_le_right hd) B b ν hb' hν, hW₂, U, hU, hiso, hpre⟩

end Desingularization.FunctorialResolution.Composition
