import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupCompSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.EventualEffectiveCartier
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackEventuallyPowMul : Prop :=
  ∀ (X W₁ : Scheme.{u}) [IsNoetherian X] [IsReduced X] (π₁ : W₁ ⟶ X) [IsProper π₁]
    (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsNowhereDense (I.support : Set X) →
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    (J.support : Set W₁) ⊆ (I.comap π₁).support → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap π₁ = (I.comap π₁) ^ d * J

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.effectiveCartier_eventually_of_pullback_pow_mul (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackEventuallyPowMul.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackIsEffectiveCartierEventually.{u} := by
  intro X W₁ W₂ π₁ π₂ I J hS
  obtain ⟨hNo, hRed, hPr, hI, -, hnorm, hsupp, h₁, h₂⟩ := hS
  obtain ⟨d₀, hd⟩ := hK X W₁ π₁ I J hI hnorm hsupp h₁
  refine ⟨d₀, fun d hd' => ?_⟩
  rw [Scheme.IdealSheafData.comap_comp, hd d hd', _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π₁) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₁
  have hJ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_pow ?_ d) hJ2
  obtain ⟨B₂, b₂, ν₂, hb₂, hνb, -, hN, U₂, -, hiso, hpre⟩ := h₂
  subst hνb
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense (ν₂ ≫ b₂) hL (fun t => (hN t).1) ?_
  have hD : Dense (((ν₂ ⁻¹ᵁ U₂ : W₂.Opens) : Set W₂) ∩ ((J.comap (ν₂ ≫ b₂)).support : Set W₂)ᶜ) :=
    hpre.inter_of_isOpen_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hJ2) (ν₂ ⁻¹ᵁ U₂).2
  refine hD.mono ?_
  rintro t ⟨ht1, ht2⟩
  have hiso' : IsIso (b₂ ∣_ J.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b₂ J hb₂
  have ht2' : ν₂ t ∈ b₂ ⁻¹ᵁ J.support.compl := by
    rw [Scheme.IdealSheafData.support_comap] at ht2
    exact ht2
  have i1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν₂ U₂ t ht1
  have i2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict b₂ J.support.compl (ν₂ t) ht2'
  intro a c hac
  simp only [Scheme.Hom.stalkMap_comp] at hac
  exact i2 (i1 hac)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.EventualEffectiveCartier
