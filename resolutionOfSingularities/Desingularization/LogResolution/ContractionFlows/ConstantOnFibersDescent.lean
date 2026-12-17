import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.FrobeniusRootSubstitution
import Desingularization.LogResolution.ContractionFlows.FlatQuotientConditions
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

theorem quotientSurjectiveFiniteFibers_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : QuotientSurjectiveFiniteFibers k p := by
  intro j P _ _ _ w hP hq
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  obtain ⟨d, bas, hB⟩ := exists_isOrthonormalBasis_of_isQuotientPolydisc hq
  have hrad : IsRadicial p w := hq.2.2.2
  exact ⟨fun g hg => hB.supNorm_subst hg, fun z hz =>
    ⟨hB.exists_evalTsum_eq_of_isRadicial hp.out.pos hrad hz, hB.finite_setOf_evalTsum_eq hz⟩⟩

theorem descendsOfConstantOnFibers_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : DescendsOfConstantOnFibers k p := by
  intro j P _ _ _ w f hP hq hf hconst
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨d, bas, hB⟩ := exists_isOrthonormalBasis_of_isQuotientPolydisc hq
  obtain ⟨N, g, hg, hfg⟩ := hB.exists_pow_eq_subst_of_constant_on_fibers hP hq.2.2.2 hf hconst
  obtain ⟨G₁, hG₁, hf1⟩ := hB.exists_eq_subst_of_pow_char_pow_eq_subst hq.2.1 N hf hg hfg
  exact ⟨G₁, hG₁, by rw [hf1, hB.supNorm_subst hG₁], hf1⟩

end Desingularization.LogResolution.ArtinSchreierFlows
