import Desingularization.LogResolution.AdditivePolynomials.SpectralNormIntermediateField
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E]
  [NormedField P] [NormedAlgebra E P]

lemma isClosed_of_finiteDimensional (L : IntermediateField E P) [FiniteDimensional E L] : IsClosed (L : Set P) :=
  Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.toSubalgebra)

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma monomialEval_mem {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) {b : σ → P}
    (hb : ∀ i, b i ∈ L) (I : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I ∈ L := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (hb i) _

lemma evalTsum_mem_of_isClosed {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) (hL : IsClosed (L : Set P))
    {b : σ → P} (hb : ∀ i, b i ∈ L) {F : MvPowerSeries σ P} (hF : ∀ I, coeff I F ∈ L) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b F ∈ L := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  by_cases hs : Summable fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I
  · refine hL.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun I _ => mul_mem (hF I) (monomialEval_mem L hb I)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem L

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
