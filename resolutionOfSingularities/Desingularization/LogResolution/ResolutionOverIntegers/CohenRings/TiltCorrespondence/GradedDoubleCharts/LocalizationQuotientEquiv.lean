import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PartialRegularSystemOfParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

universe u

section

variable {P : Type u} [CommRing P] (I : Ideal P) (d : P)

noncomputable def toAwayQuotient : P →+* Localization.Away (Ideal.Quotient.mk I d) :=
  (algebraMap (P ⧸ I) (Localization.Away (Ideal.Quotient.mk I d))).comp (Ideal.Quotient.mk I)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
