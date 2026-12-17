import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.GenericConjugation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem quotientHomogeneous_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap.{u} k p) : QuotientHomogeneous k p := by
  intro j P _ _ _ G β hβ Δ ρ r w β' hρ Δ' hfree hhom hgen htow hcard hinv hβeq
  have hPbig := hβ.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hPbig.sph
  have : CharP P p := charP_of_algebra (k := k) P
  have : IsAlgClosed P := hPbig.ac
  have : ExpChar P p := ExpChar.prime Fact.out
  have : PerfectRing P p := inferInstance
  obtain ⟨hquot, hsup, -, -⟩ := hTL j P (isMaximalValuedField_of_big hPbig) r _ htow
  refine ⟨hPbig, ?_, ?_, ?_⟩
  · exact constantNorm_jac_of_eq_subst (fun m => isBounded_coe G (β' m)) (admissible_zero_of_isQuot hquot) hquot.2.1
      (fun g hg => (hsup g hg).2) hβeq hβ.jc
  · exact homAll_empty_of_eq_subst_of_isArtinSchreierTower hTL hIB hPbig hρ hfree hhom htow hcard hinv (fun m => isBounded_coe G (β' m)) hβeq
  · exact exists_isometry_conj_of_genericConjugateOrigin hTL hIB hExistsTowerFieldMap hPbig G β β' w Δ hρ hfree hgen htow hcard hinv hβeq

end Desingularization.SemistableReduction.UniversalPolydiscs
