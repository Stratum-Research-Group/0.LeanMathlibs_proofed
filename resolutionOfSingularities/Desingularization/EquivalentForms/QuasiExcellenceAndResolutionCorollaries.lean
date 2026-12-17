import Desingularization.EquivalentForms.QuasiExcellenceFromCohenRings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ReesBlowupCharts.QuasiExcellentFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.SingularLocusClosed
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldGenericRegularityResults
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentFieldSchemes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.Closedness

open AlgebraicGeometry

universe u

namespace Desingularization

theorem finiteTypeQuasiExcellentTheorem : FiniteTypeQuasiExcellentTheorem.{u} :=
  Desingularization.finiteTypeQuasiExcellentTheorem_of_finiteTypeIsQuasiExcellentOfFrobeniusFinite Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence.finiteTypeIsQuasiExcellentOfFrobeniusFinite

theorem residueFieldFiniteGenerationTheorem : ResidueFieldFiniteGenerationTheorem.{u} :=
  Desingularization.residueFieldFiniteGenerationTheorem_of_residueFieldFinitelyGenerated Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.residueField_fg

theorem fFiniteFiniteGenerationTheorem : FFiniteFiniteGenerationTheorem.{u} :=
  Desingularization.fFiniteFiniteGenerationTheorem_of_frobeniusFiniteStableUnderFiniteType Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.isFrobeniusFinite_of_fg

theorem singularLocusClosedTheorem : SingularLocusClosedTheorem.{u} :=
  Desingularization.singularLocusClosedTheorem_of_isClosedSingularLocusOfFiniteType Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.isClosed_singularLocus_of_finiteType

theorem isQuasiExcellentRing_perfectField (K : Type u) [Field K] [PerfectField K] : IsQuasiExcellentRing K :=
  Desingularization.isQuasiExcellentRing_of_isQuasiExcellentCommRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.isQuasiExcellentCommRing_of_perfectField K)

theorem isQuasiExcellentRing_fFiniteField (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (h : (frobenius K p).Finite) : IsQuasiExcellentRing K :=
  Desingularization.isQuasiExcellentRing_of_isQuasiExcellentCommRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.isQuasiExcellentCommRing_of_isFrobeniusFinite p K h)

theorem isQuasiExcellentRing_int : IsQuasiExcellentRing (ULift.{u} ℤ) :=
  Desingularization.isQuasiExcellentRing_of_isQuasiExcellentCommRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.isQuasiExcellentRing_ulift_int

theorem hasFFiniteResidueFieldAt_spec_int (x : Spec (CommRingCat.of (ULift.{u} ℤ))) :
    HasFFiniteResidueFieldAt _ x :=
  Desingularization.hasFFiniteResidueFieldAt_of_hasFrobeniusFiniteResidueFields Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.FrobeniusFiniteResidueFields.fFiniteResidueFields_spec_int x

theorem completeDVRQuasiExcellentTheorem : CompleteDVRQuasiExcellentTheorem.{u} :=
  Desingularization.completeDVRQuasiExcellentTheorem_of_quasiExcellentOfFiniteTypeCompleteDVR Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.quasiExcellentOfFiniteTypeCompleteDVR

theorem logResolutionOverQuasiExcellent_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) :
    LogResolutionOverQuasiExcellent.{u} :=
  logResolutionOverQuasiExcellent_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem

theorem logResolutionPerfectCharP_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : LogResolutionPerfectCharP.{u} :=
  logResolutionPerfectCharP_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem isQuasiExcellentRing_perfectField

theorem resolutionPerfectCharP_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionPerfectCharP.{u} :=
  resolutionPerfectCharP_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem singularLocusClosedTheorem isQuasiExcellentRing_perfectField

theorem logResolutionFFiniteField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : LogResolutionFFiniteField.{u} :=
  logResolutionFFiniteField_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem isQuasiExcellentRing_fFiniteField

theorem resolutionFFiniteField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionFFiniteField.{u} :=
  resolutionFFiniteField_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem singularLocusClosedTheorem isQuasiExcellentRing_fFiniteField

theorem logResolutionCharZeroField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) :
    LogResolutionCharZeroField.{u} :=
  logResolutionCharZeroField_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem isQuasiExcellentRing_perfectField

theorem resolutionCharZeroField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionCharZeroField.{u} :=
  resolutionCharZeroField_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem singularLocusClosedTheorem isQuasiExcellentRing_perfectField

theorem logResolutionNumberField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : LogResolutionNumberField.{u} :=
  logResolutionNumberField_of_charZeroField (Desingularization.logResolutionCharZeroField_of_strictLogResolution hS)

theorem resolutionNumberField_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionNumberField.{u} :=
  resolutionNumberField_of_charZeroField (Desingularization.resolutionCharZeroField_of_strictLogResolution hS)

theorem logResolutionInt_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : LogResolutionInt.{u} :=
  logResolutionInt_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem isQuasiExcellentRing_int hasFFiniteResidueFieldAt_spec_int

theorem resolutionInt_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionInt.{u} :=
  resolutionInt_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem singularLocusClosedTheorem isQuasiExcellentRing_int
    hasFFiniteResidueFieldAt_spec_int

theorem logResolutionRingOfIntegers_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) :
    LogResolutionRingOfIntegers.{u} :=
  logResolutionRingOfIntegers_of_int (Desingularization.logResolutionInt_of_strictLogResolution hS)

theorem resolutionRingOfIntegers_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionRingOfIntegers.{u} :=
  resolutionRingOfIntegers_of_int (Desingularization.resolutionInt_of_strictLogResolution hS)

theorem logResolutionWittVectors_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : LogResolutionWittVectors.{u} :=
  logResolutionWittVectors_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem completeDVRQuasiExcellentTheorem

theorem resolutionWittVectors_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u}) : ResolutionWittVectors.{u} :=
  resolutionWittVectors_of hS finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem singularLocusClosedTheorem completeDVRQuasiExcellentTheorem

end Desingularization

