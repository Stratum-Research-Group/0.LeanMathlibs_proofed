import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.ArtinSchreierReductionOverPerfectField
import Desingularization.CompleteValuedFields.SupNormEvalTsum
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem existsArtinSchreierUniversalSolutionEverywhere_of_artinSchreierReduction {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hred : ArtinSchreierUniversal.ArtinSchreierReduction k p) : ExistsArtinSchreierUniversalSolutionEverywhere k p := by
  intro P _ _ _ hP π y₀ H hπ hH hy₀ hπ1 _ hfin
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : IsAlgClosed P := hP.ac
  by_cases hA : ∀ r : ℝ, 0 < r → r < 1 → ArtinSchreierSplitsOn p π H 0 r
  · exact ArtinSchreierUniversal.exists_isArtinSchreierUniversal_of_artinSchreierSplitsOn p hP.onto hπ hπ1 hH hy₀ hA
  · have hB : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r := by
      push Not at hA; exact hA
    obtain ⟨g, G, hgB, hg0, hdec, hG1, hGn⟩ := hred P hP π H hπ hπ1 hH hB hfin
    exact ArtinSchreierUniversal.exists_isArtinSchreierUniversal_of_linearCoeff_dominant p hπ hπ1 hH hy₀
      (fun β => IsAlgClosed.exists_pow_nat_eq β hp.out.pos) hgB hg0 hdec hG1 hGn

theorem existsArtinSchreierUniversalSolutionEverywhere_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsArtinSchreierUniversalSolutionEverywhere k p :=
  existsArtinSchreierUniversalSolutionEverywhere_of_artinSchreierReduction ArtinSchreierUniversal.artinSchreierReduction_of_perfectBaseField

end Desingularization.LogResolution.ArtinSchreierFlows
