import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing
universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

variable (p : CohenPowerSeriesBase.{u})

instance instIsNoetherianRingPowerSeriesRing : IsNoetherianRing (PowerSeriesBaseRing.{u} p) := p.hB.noeth

instance instIsDomainPowerSeriesRing : IsDomain (PowerSeriesBaseRing.{u} p) := NoZeroDivisors.to_isDomain _

theorem isNoetherianRing : IsNoetherianRing (PowerSeriesBaseRing.{u} p) := p.hB.noeth

theorem maximalIdeal_eq_span_residueChar_parameters : IsLocalRing.maximalIdeal (PowerSeriesBaseRing.{u} p) = Ideal.span (insert ((p : ℕ) : PowerSeriesBaseRing.{u} p) (Set.range p.parameters)) := p.hB.maxl

theorem finiteNormalization : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization (PowerSeriesBaseRing.{u} p) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p.p p.κ (PowerSeriesBaseRing.{u} p) p.red p.e p.m0 p.s p.parameters p.φ p.hB

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing
universe u
variable (p : CohenPowerSeriesBase.{u})

theorem chartAxioms : ChartAxioms (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase (PowerSeriesBaseRing.{u} p) p.hB
theorem gradingProperties : GradingProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties (PowerSeriesBaseRing.{u} p) p.hB
theorem varietyProperties : VarietyProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties (PowerSeriesBaseRing.{u} p) p.hB
theorem normalizationFinite : NormalizationFinite (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem idealSheafProperties : IdealSheafProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties (PowerSeriesBaseRing.{u} p) p.hB
theorem integralClosureProperties : IntegralClosureProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties (PowerSeriesBaseRing.{u} p) p.hB
theorem normalizedBlowupProperties : NormalizedBlowupProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem krullDomainProperty : KrullDomainProperty (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty (PowerSeriesBaseRing.{u} p) p.hB
theorem valuativePointProperties : ValuativePointProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties (PowerSeriesBaseRing.{u} p) p.hB
theorem normalizedBlowupCalculus : NormalizedBlowupCalculus (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem extensionByClosure : ExtensionByClosure (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extensionByClosure (PowerSeriesBaseRing.{u} p) p.hB
theorem blowupBlowupEqBlowupMul : BlowupBlowupEqBlowupMul (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.blowupBlowupEqBlowupMul_of_frobeniusLiftBase (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem modelProperties : ModelProperties (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem chartTubeIsCompact : ChartTubeIsCompact (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartTubeIsCompact (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem tubeTopologyContinuity : TubeTopologyContinuity (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.tubeTopologyContinuity (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem normalizedBlowupIsVariety : NormalizedBlowupIsVariety (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem iteratedBlowupIsBlowup : IteratedBlowupIsBlowup (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.iteratedBlowupIsBlowup_of_frobeniusLiftBase (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem extendByClosure_isAdmissibleIdeal : ExtendByClosureIsQIdeal (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extendByClosure_isAdmissibleIdeal (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem openSubsetIsVariety : OpenSubsetIsVariety (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety (PowerSeriesBaseRing.{u} p) p.hB
theorem pullbackIsQIdeal : PullbackIsAdmissibleIdeal (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.pullbackIsQIdeal (PowerSeriesBaseRing.{u} p) p.hB (finiteNormalization p)
theorem isRegularLocalRingOfSnc : IsRegularLocalRingOfSnc (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.isRegularLocalRingOfSnc (PowerSeriesBaseRing.{u} p) p.hB
theorem monomialIdealIntersectColonPrime : MonomialIdealIntersectColonPrime (PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime (PowerSeriesBaseRing.{u} p) p.hB

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties
