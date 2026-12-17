import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
  [CharP κ p] (red : k →+* κ) (e m : ℕ) (s : Fin e → k) (t : Fin m → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (l : ℕ) (v : Fin l → K') (G : TorusGrading k K' l) (I : IdealSheaf k K'),
  (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) → AlgebraicIndependent K v →
  IntermediateField.adjoin K (Set.range v) = ⊤ → (∀ f : K, algebraMap K K' f ∈ G.pc 0) →
  (∀ i, v i ∈ G.pc (Pi.single i 1)) → IsCoherentIdeal (prodAffineSpace F₀.X v) I → G.IsHomogeneousIdeal (prodAffineSpace F₀.X v) I →
  (∀ R' ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I R') →
  IsNormalVariety (normalizedBlowup (prodAffineSpace F₀.X v) I) ∧
  ∀ R' ∈ normalizedBlowup (prodAffineSpace F₀.X v) I, (1 : K') ∉ pullToExtension F₀.X F₀.π R' →
    ∃ (c : ZariskiChart p F₀.π F₀.X) (E : Finset K'), (∀ χ ∈ E, IsLaurentMonomial c v χ) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K')) ∧ G.IsHomogeneous (toricChart c.A (E : Set K')) ∧
      R' ∈ spec (toricChart c.A (E : Set K')) ∧ spec (toricChart c.A (E : Set K')) ⊆ normalizedBlowup (prodAffineSpace F₀.X v) I ∧
      (∀ R'' ∈ normalizedBlowup (prodAffineSpace F₀.X v) I, R'' ∈ spec (toricChart c.A (E : Set K')) ↔
        (mapToExtensionField (K' := K') c.A ≤ R'' ∧ ∀ χ ∈ E, χ ∈ R'')) ∧
      True

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart
