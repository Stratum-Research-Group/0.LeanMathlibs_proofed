import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Descent
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientPoints
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

theorem quotientPoints_of_charP {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : quotientPoints k p := by
  intro j P _ _ _ w hP hq
  have := completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  obtain ⟨d, bas, hB⟩ := basis_of_isQuotient hq
  have hrad : radical p w := hq.2.2.2
  refine ⟨fun g hg => hB.supNorm_map hg, fun z hz => ?_⟩
  exact ⟨hB.exists_point hp.out.pos hrad hz, hB.fiber_finite hz⟩

theorem hasConstantFibers_of_charP {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : HasConstantFibers k p := by
  intro j P _ _ _ w f hP hq hf hconst
  have := completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨d, bas, hB⟩ := basis_of_isQuotient hq
  obtain ⟨N, g, hg, hfg⟩ := hB.pow_mem_range hP hq.2.2.2 hf hconst
  obtain ⟨G₁, hG₁, hf1⟩ := hB.pow_descends hq.2.1 N hf hg hfg
  refine ⟨G₁, hG₁, ?_, hf1⟩
  rw [hf1, hB.supNorm_map hG₁]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
