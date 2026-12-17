import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem polynomialUniversality_of_reduction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hred : ArtinSchreierReduction.ReductionData k p) : SplitsUniversallyAtPoints k p := by
  intro P _ _ _ hP π y₀ H hπ hH hy₀ hπ1 _ hfin
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : IsAlgClosed P := hP.ac
  by_cases hA : ∀ r : ℝ, 0 < r → r < 1 → SplitsOn p π H 0 r
  · exact ArtinSchreierReduction.global_of_not_dvd p hP.onto hπ hπ1 hH hy₀ hA
  · have hB : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ SplitsOn p π H 0 r := by
      push Not at hA
      exact hA
    obtain ⟨g, G, hgB, hg0, hdec, hG1, hGn⟩ := hred P hP π H hπ hπ1 hH hB hfin
    exact ArtinSchreierReduction.global_of_dvd p hπ hπ1 hH hy₀
      (fun β => IsAlgClosed.exists_pow_nat_eq β hp.out.pos) hgB hg0 hdec hG1 hGn

theorem splitsUniversallyAtPoints_of_infinitePerfectField {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    SplitsUniversallyAtPoints k p :=
  polynomialUniversality_of_reduction ArtinSchreierReduction.reductionData_of_infinitePerfectField

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
