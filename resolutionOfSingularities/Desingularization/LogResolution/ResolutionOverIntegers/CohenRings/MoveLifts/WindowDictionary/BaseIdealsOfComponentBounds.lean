import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BaseIdealsOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal

theorem existsBaseIdealOfTiltIdeal_of_homogeneousComponentNormLe (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hH : ForallHomogeneousComponentNormLe p Λ kb) : TiltIdealCorrespondence.ExistsBaseIdealOfTiltIdeal p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -⟩ := id hstd
  exact existsBaseIdealOfTiltIdeal_of_finiteNormalization p Λ kb (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e₀ m s₀ t φ₀ hW)
    hH O Vp red t KV F eqv V Tv r₀ om hstd yy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal
