import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.ConjugatePairTaylor
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem quotientHomogeneous_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap.{u} k p) : QuotientHomogeneous k p := by
  intro j P _ _ _ G β hβ Δ ρ r w β' hρ Δ' hfree hhom hgen htow hcard hinv hβeq
  have hPbig := hβ.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hPbig.sph
  have : CharP P p := charP_of_algebra (k := k) P
  have : IsAlgClosed P := hPbig.ac
  have : ExpChar P p := ExpChar.prime Fact.out
  have : PerfectRing P p := inferInstance
  obtain ⟨hquot, hsup, -, -⟩ := hTL j P (isMaximalValuedField_of_isLargeValuedField hPbig) r _ htow
  refine ⟨hPbig, ?_, ?_, ?_⟩
  · exact hasConstantNorm_jacobian_of_eq_subst (fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (β' m)) (isAdmissibleSubst_zero_of_isQuotientPolydisc hquot) hquot.2.1
      (fun g hg => (hsup g hg).2) hβeq hβ.jc
  · exact isHomogeneousEverywhere_of_eq_subst_of_isArtinSchreierTower hTL hIB hPbig hρ hfree hhom htow hcard hinv (fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (β' m)) hβeq
  · exact exists_isConjugatePair_taylor_of_genericConjugateToOrigin hTL hIB hExistsTowerFieldMap hPbig G β β' w Δ hρ hfree hgen htow hcard hinv hβeq

end Desingularization.LogResolution.FiberSystems
