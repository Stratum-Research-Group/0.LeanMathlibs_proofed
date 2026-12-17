import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GenericAdmissibility
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem quotient_map_isAutomorphism {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : towerOfExtensions.{u} p) (hIB : invariantBaseChange.{u} p) (hSigmaExtension : sigmaExtension.{u} k p) : quotientPropertyDatum k p := by
  intro j P _ _ _ G β hβ Δ ρ r w β' hρ Δ' hfree hhom hgen htow hcard hinv hβeq
  have hPbig := hβ.big
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hPbig.sph
  have : CharP P p := charP_of_algebra (k := k) P
  have : IsAlgClosed P := hPbig.ac
  have : ExpChar P p := ExpChar.prime Fact.out
  have : PerfectRing P p := inferInstance
  obtain ⟨hquot, hsup, -, -⟩ := hTL j P (isMaximallyComplete_of_largeAction hPbig) r _ htow
  refine ⟨hPbig, ?_, ?_, ?_⟩
  · exact isLocallyConstant_jacobian_of_subst (fun m => hasBoundedCoeffs_of_isBigO G (β' m)) (admissibleZero_of_quotient hquot) hquot.2.1
      (fun g hg => (hsup g hg).2) hβeq hβ.jc
  · exact admissible_all_degrees hTL hIB hPbig hρ hfree hhom htow hcard hinv (fun m => hasBoundedCoeffs_of_isBigO G (β' m)) hβeq
  · exact admissible_generic hTL hIB hSigmaExtension hPbig G β β' w Δ hρ hfree hgen htow hcard hinv hβeq

end Desingularization.SemistableReduction.RegularModels.HullDynamics
