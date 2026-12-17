import Desingularization.FunctorialResolution.Ingredients.ColonIntegralClosure
import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.FunctorialResolution.CanonicityOfNormalization
import Desingularization.FunctorialResolution.EssFiniteTypeNormalization.FinitenessOfNormalization
import Desingularization.FunctorialResolution.NormalizedBlowupOfIntegralClosurePowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.NormalizedBlowupIdeals

theorem exists_invariant_ideal_of_normalized_blowup_of_stable (hB : PowMulIntegralClosureColonPowStableUnderLocalization.{u}) : ExistsInvariantLocalCenterOfNormalizedBlowup.{u} := by
  intro k _ _ p _ _ j R W w hw K Lb I₀ Xp π _ _ KK hπ hK hreg hEC hL hKL hKKs hnn hI₀ hKinv hLinv hI₀inv
  obtain ⟨hN, hR⟩ := Desingularization.FunctorialResolution.GenericPoints.towerLocalization_noetherian_reduced k j R W w
  have := hN
  have := hR
  obtain ⟨a, s, d, hbl, hsupp, hint⟩ := exists_isBlowup_pow_mul_integralClosure normalizedBlowup_integralClosure_pow normalization_canonical π K Lb I₀ KK hK hπ hEC hL hKL hnn
    (EssFiniteTypeNormalization.finite_normalization_of_essFiniteType k j R W w)
  refine ⟨a, ⟨?_, Xp, π, hbl, hreg⟩, ?_⟩
  · have hC : IsClosed (R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.scheme.presheaf.stalk w)}) :=
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
        (IsLocalRing.maximalIdeal.isMaximal _)).preimage (R.localSchemeToSpecStalk W w).continuous
    refine hsupp.trans (closure_minimal ?_ hC)
    rintro _ ⟨n, hn, rfl⟩
    rcases hn with h | h
    · exact hI₀ h
    · have := hKKs h
      simpa [Scheme.Hom.comp_base] using this
  · intro Y y hy a' b' ha hb
    have h1 := hB k j R W Y w y a' ha a I₀ K Lb s d hint
    have h2 := hB k j R W Y w y b' hb a I₀ K Lb s d hint
    rw [hKinv Y y hy a' b' ha hb, hLinv Y y hy a' b' ha hb, hI₀inv Y y hy a' b' ha hb] at h1
    exact Scheme.IdealSheafData.ext (funext fun U => SetLike.coe_injective ((h1 U).trans (h2 U).symm))

end Desingularization.FunctorialResolution
