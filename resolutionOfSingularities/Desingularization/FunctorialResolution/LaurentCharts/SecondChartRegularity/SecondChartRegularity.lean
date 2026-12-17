import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.SecondBlowupCover
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.SecondChartRegularity
universe u

section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.RegularOffCenterOnPieces : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (k : Type u) [Field k] [Algebra k (FractionRing A)]
    (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (La Ls Lb Le : List A) (N i₁ l₁ e : ℕ) (𝔞 𝔟 Sj 𝔧 : Ideal A) (r d : ℕ) (𝔡 : Fin r → Ideal A),
    Ideal.span {x | x ∈ La} = 𝔞 → Ideal.span {x | x ∈ Ls} = Sj →
    Ideal.span {x | x ∈ Lb} = 𝔟 → Ideal.span {x | x ∈ Le} = Sj ^ e →
    (∀ x ∈ La, x ≠ 0) → (∀ x ∈ Ls, x ≠ 0) → (∀ x ∈ Lb, x ≠ 0) → (∀ x ∈ Le, x ≠ 0) →
    i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length → l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length →
    (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj) → ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟 →
    𝔟 = 𝔞 * 𝔧 → _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 Sj 𝔡 d →
    ∀ (F : FractionRing A) (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁), F ≠ 0 → ∀ (bP : A) (δ : Fin r → A), bP ∈ 𝔟 → bP ≠ 0 →
      (∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0) →
      (∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      (∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      ((∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
          algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
        ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) →
      (∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F))
        (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) Sj

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.SecondChartRegularity
