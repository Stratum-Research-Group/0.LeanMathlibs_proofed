import Desingularization.LogResolution.OrthonormalFrames.NormalFormEverywhere
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.NormalFormEverywhere

theorem hasNormalFormEverywhere (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.LogResolution.DeckTransformations.HasNormalFormEverywhere.{u} k iF p :=
  @Desingularization.LogResolution.DeckTransformations.ValuationPBasis.hasNormalFormEverywhere.{u} k iF p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.NormalFormEverywhere

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem hasNormalFormEverywhere_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.HasNormalFormEverywhere.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.NormalFormEverywhere.hasNormalFormEverywhere (ULift.{u} (ZMod p)) p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
