import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.FinitenessOfBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.CompositionPushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.normalizedBlowupCompositionPushforward : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.NormalizedBlowupCompositionPushforward.{u} := by
  intro X W₁ W₂ _ _ π₁ π₂ I J hI hJ h₁ h₂
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_isEffectiveCartier_composedIdeal_comap π₁ π₂ I J h₁ h₂
  obtain ⟨f, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_isFinite_of_isBlowup_composedIdeal π₁ π₂ I J h₁ h₂
  refine ⟨max e f, fun d hd => ?_⟩
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (π₂ ≫ π₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d)
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d)
  have hcart : _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap (π₂ ≫ π₁)) :=
    he d (le_of_max_le_left hd)
  have hlift : hb.lift (π₂ ≫ π₁) hcart ≫ b = π₂ ≫ π₁ := hb.lift_comp (π₂ ≫ π₁) hcart
  have hblow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d) := hb
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W₂ := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := h₂
    exact h
  obtain ⟨U, hU, hiso, hpre⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_dense_isIso_restrict π₁ π₂ I J hI hJ h₁ h₂ d B b (hb.lift (π₂ ≫ π₁) hcart) hblow hlift
  exact ⟨B, b, hb.lift (π₂ ≫ π₁) hcart, hblow, hlift,
    hf d (le_of_max_le_right hd) B b (hb.lift (π₂ ≫ π₁) hcart) hblow hlift,
    hnorm, U, hU, hiso, hpre⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.CompositionPushforward
