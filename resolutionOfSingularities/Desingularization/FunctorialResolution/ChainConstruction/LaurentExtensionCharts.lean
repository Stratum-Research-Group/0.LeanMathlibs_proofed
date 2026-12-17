import Desingularization.FunctorialResolution.ChainConstruction.RegularChartConditions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

def ChartIsLaurentExtension : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A) (Q : BigradedData A K), Q.bigradedAlgebra.FG →
    ∀ (s : Finset ℕ) (e : ℕ → K), (∀ D ∈ s, e D ∈ Q.piece 0) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
    ∀ g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'),
      ∃ Θ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) ≃+*
          AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) (Fin 2 →₀ ℤ),
        ∀ (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) (z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)),
          (z : Localization.Away (ρ g)) = Localization.awayMap ρ g (y : Localization.Away g) →
            Θ z = AddMonoidAlgebra.single 0 y

end

end Desingularization.FunctorialResolution.ChainConstruction
