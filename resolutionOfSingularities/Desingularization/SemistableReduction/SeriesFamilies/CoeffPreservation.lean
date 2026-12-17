import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservationLocalization
import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservationNormalizedBlowup
import Desingularization.SemistableReduction.SeriesFamilies.PrincipalSpanIn
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem coeffPreservationProperties (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : BirationalAlgebra.KrullProperty k) (hIc : BirationalAlgebra.IntegralClosureProperties k) (hN : BirationalAlgebra.NormalizationFinite k)
    (hA : CoeffSpanProperties k) (hS : DeformationExtensionProperties k) : CoeffPreservationProperties k where
  kalg := LiftSeries.forall_preservesCoeffs_and_radius_mem k
  kloc := LiftSeries.forall_preservesCoeffs_of_isLocalizationOf k hA
  kspan := LiftSeries.forall_hasCoeffsIn_spanIn k
  kadjoin := LiftSeries.forall_hasCoeffsIn_adjoin k
  krad := LiftSeries.forall_preservesCoeffs_rad k
  cic := NormalizationPreservesCoeffs.forall_hasCoeffsIn_of_mul_pow k
  mapsCoeffsInto_normalization := NormalizationPreservesCoeffs.forall_preservesCoeffs_normalize k hB hN
  kicl := NormalizationPreservesCoeffs.forall_preservesCoeffs_integralClosure k hB hIc
  preserves_normalizedBlowupChart := NormalizationPreservesCoeffs.forall_preservesCoeffs_normalizedBlowupChart k hB hN hIc hA
  princ := LiftSeries.forall_mapsToUnitMultiple_of_hasCoeffsIn_integralClosure k hIc
  kmono := LiftSeries.mapsToUnitMultiple_of_subset_rad_singleton k hB hK hA
  ff := PrincipalSpans.forall_subset_of_spanIn_subset k hB hS
  exists_eq_span_singleton_of_isGenericTranslate := PrincipalSpans.forall_exists_eq_spanIn_singleton k hB hS
  exists_isGenericTranslate := LiftSeries.forall_exists_isGenericTranslate k hB

end Desingularization.SemistableReduction.BallFamilies
