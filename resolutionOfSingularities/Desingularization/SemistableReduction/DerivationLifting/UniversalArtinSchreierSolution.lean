import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.ArtinSchreierReductionOverPerfectField
import Desingularization.CompleteValuedFields.SupNormEvalTsum
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem artinSchreierUniversalSolutionRecentred_of_reductionOfNonsplit {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hred : UniversalArtinSchreier.ArtinSchreierReductionOfNonsplit k p) : ArtinSchreierUniversalSolutionRecentred k p := by
  intro P _ _ _ hP π y₀ H hπ hH hy₀ hπ1 _ hfin
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : IsAlgClosed P := hP.ac
  by_cases hA : ∀ r : ℝ, 0 < r → r < 1 → ArtinSchreierSplitsOn p π H 0 r
  · exact UniversalArtinSchreier.exists_universalArtinSchreierSolution_of_splitsOn p hP.onto hπ hπ1 hH hy₀ hA
  · have hB : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r := by
      push Not at hA; exact hA
    obtain ⟨g, G, hgB, hg0, hdec, hG1, hGn⟩ := hred P hP π H hπ hπ1 hH hB hfin
    exact UniversalArtinSchreier.exists_universalArtinSchreierSolution_of_one_lt_norm_coeff_one p hπ hπ1 hH hy₀
      (fun β => IsAlgClosed.exists_pow_nat_eq β hp.out.pos) hgB hg0 hdec hG1 hGn

theorem artinSchreierUniversalSolutionRecentred_of_infinite_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ArtinSchreierUniversalSolutionRecentred k p :=
  artinSchreierUniversalSolutionRecentred_of_reductionOfNonsplit UniversalArtinSchreier.artinSchreierReductionOfNonsplit_of_perfectBaseField

end Desingularization.SemistableReduction.ArtinSchreierDiscs
