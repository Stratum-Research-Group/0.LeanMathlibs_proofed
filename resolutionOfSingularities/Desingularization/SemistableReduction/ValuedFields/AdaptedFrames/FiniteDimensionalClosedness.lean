import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SpectralNorm
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E]
  [NormedField P] [NormedAlgebra E P]

lemma isClosed_of_finiteDimensional (L : IntermediateField E P) [FiniteDimensional E L] : IsClosed (L : Set P) :=
  Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.toSubalgebra)

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma monomial_mem {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) {b : σ → P}
    (hb : ∀ i, b i ∈ L) (I : σ →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I ∈ L := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (hb i) _

lemma eval_mem {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) (hL : IsClosed (L : Set P))
    {b : σ → P} (hb : ∀ i, b i ∈ L) {F : MvPowerSeries σ P} (hF : ∀ I, coeff I F ∈ L) :
    evalAt b F ∈ L := by
  classical
  rw [eval_eq_tsum]
  by_cases hs : Summable fun I => coeff I F * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I
  · refine hL.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun I _ => mul_mem (hF I) (monomial_mem L hb I)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem L

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
