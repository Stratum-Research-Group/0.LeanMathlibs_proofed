import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.Composition

def ComposedIdealPullback : Prop :=
  ∀ (X W₁ : Scheme.{u}) [IsNoetherian X] [IsReduced X] (π₁ : W₁ ⟶ X) [IsProper π₁]
    (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsNowhereDense (I.support : Set X) →
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    (J.support : Set W₁) ⊆ (I.comap π₁).support → Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π₁ I →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (composedIdeal π₁ I J d).comap π₁ = (I.comap π₁) ^ d * J

theorem effectiveCartier_of_composedIdealPullback (hK : ComposedIdealPullback.{u}) : CompositionEffectiveCartier.{u} := by
  intro X W₁ W₂ π₁ π₂ I J hS
  obtain ⟨hNo, hRed, hPr, hI, -, hnorm, hsupp, h₁, h₂⟩ := hS
  obtain ⟨d₀, hd⟩ := hK X W₁ π₁ I J hI hnorm hsupp h₁
  refine ⟨d₀, fun d hd' => ?_⟩
  rw [Scheme.IdealSheafData.comap_comp, hd d hd', Scheme.IdealSheafData.comap_mul,
    Scheme.IdealSheafData.comap_pow]
  have hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap π₁) := isEffectiveCartier_comap_of_isNormalizedBlowup h₁
  have hJ2 : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (J.comap π₂) := isEffectiveCartier_comap_of_isNormalizedBlowup h₂
  refine isEffectiveCartier_mul (isEffectiveCartier_pow ?_ d) hJ2
  obtain ⟨B₂, b₂, ν₂, hb₂, hνb, -, hN, U₂, -, hiso, hpre⟩ := h₂
  subst hνb
  refine isEffectiveCartier_comap_of_dense_injective (ν₂ ≫ b₂) hL (fun t => (hN t).1) ?_
  have hD : Dense (((ν₂ ⁻¹ᵁ U₂ : W₂.Opens) : Set W₂) ∩ ((J.comap (ν₂ ≫ b₂)).support : Set W₂)ᶜ) :=
    hpre.inter_of_isOpen_left (dense_compl_support_of_isEffectiveCartier hJ2) (ν₂ ⁻¹ᵁ U₂).2
  refine hD.mono ?_
  rintro t ⟨ht1, ht2⟩
  have hiso' : IsIso (b₂ ∣_ J.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ b₂ J hb₂
  have ht2' : ν₂ t ∈ b₂ ⁻¹ᵁ J.support.compl := by
    rw [Scheme.IdealSheafData.support_comap] at ht2
    exact ht2
  have i1 := stalkMap_injective_of_isIso_restrict ν₂ U₂ t ht1
  have i2 := stalkMap_injective_of_isIso_restrict b₂ J.support.compl (ν₂ t) ht2'
  intro a c hac
  simp only [Scheme.Hom.stalkMap_comp] at hac
  exact i2 (i1 hac)

end Desingularization.FunctorialResolution.Composition
