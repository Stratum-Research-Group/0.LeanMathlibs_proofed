import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealLocalBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocalIntegralClosureFinite
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationBlowupOfPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationEquivIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocallyCanonicalNormalizedBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_locally_canonical_of_normalized_blowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsLocallyCanonicalOfNormalizedBlowup.{u} := by
  intro j R W w hw K I₀ Xp π hπ hreg hEC hnn hKI hI₀ hKinv hI₀inv
  obtain ⟨hN, hR⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced j R W w
  have := hN
  have := hR
  have hK : IsNowhereDense (K.support : Set (R.localScheme W w)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localClosedFiberNowhereDense j R W w hw).mono (hKI.trans hI₀)
  obtain ⟨a, s, d, hbl, hle, hint⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_isBlowup_intrinsic_ideal_of_normalizedBlowup _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationBlowupIntegralClosurePow _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationEquivIntegralClosure π K I₀ hK hπ hEC hnn hKI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localIntegralClosureFinite j R W w)
  refine ⟨a, ⟨?_, Xp, π, hbl, hreg⟩, ?_⟩
  · intro x hx
    apply hI₀
    have h : x ∈ ((I₀ ^ s * K ^ d).support : Set (R.localScheme W w)) :=
      Scheme.IdealSheafData.support_antitone hle hx
    rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup] at h
    rcases h with h | h
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.support_pow_le I₀ s h
    · exact hKI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.support_pow_le K d h)
  · intro Y y hy a' b' ha hb
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.intrinsicIdealLocalBaseChange j R W Y w y a' ha a I₀ K s d hint
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.intrinsicIdealLocalBaseChange j R W Y w y b' hb a I₀ K s d hint
    rw [hKinv Y y hy a' b' ha hb, hI₀inv Y y hy a' b' ha hb] at h1
    exact Scheme.IdealSheafData.ext
      (funext fun U => SetLike.coe_injective ((h1 U).trans (h2 U).symm))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocallyCanonicalNormalizedBlowup
