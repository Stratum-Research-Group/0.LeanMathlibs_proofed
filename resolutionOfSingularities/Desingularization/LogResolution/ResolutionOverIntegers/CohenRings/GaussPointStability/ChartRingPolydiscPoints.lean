import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentPolydiscGaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation.ChartRingClosedMovesArePolydiscPoints [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∃ (n : ℕ) (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (Ra : Subalgebra k K') (E : K' → LaurentPowerSeries p O n l),
      V.v π₀ < 1 ∧ ρ ≠ 0 ∧ V.v ρ < 1 ∧
      (∀ a ∈ Ra, IsRegularOnClosedMoves V N X' P a) ∧
      (∀ Q, IsMove (some N) X' P Q false → ∃ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 ≤ V.v ρ ∧
        ∀ a ∈ Ra, Q.seminorm a = laurentNormAt V π₀ h (E a) q) ∧
      (∀ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 → ballRadius V q.1 ≤ V.v ρ →
        (∀ a ∈ Ra, a ≠ 0 → laurentNormAt V π₀ h (E a) q ≠ 0) →
        ∃ Q, IsMove (some N) X' P Q false ∧ Q.R = ⊤ ∧ ∀ a ∈ Ra, Q.seminorm a = laurentNormAt V π₀ h (E a) q) ∧
      (∀ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 → ballRadius V q.1 < V.v ρ → (∀ i, V.v ((q.2.2 i : O) - 1) < 1) →
        ∃ Q, IsMove (some N) X' P Q true ∧ ∀ a ∈ Ra, Q.seminorm a = laurentNormAt V π₀ h (E a) q) ∧
      (∀ a ∈ Ra, a ≠ 0 → laurentGaussNorm V π₀ ρ h (E a) ≠ 0) ∧
      (∀ f, IsRegularOnClosedMoves V N X' P f → ∃ a ∈ Ra, ∃ s ∈ Ra, s ≠ 0 ∧ f * s = a ∧
        ∀ Q, IsMove (some N) X' P Q false → Q.seminorm s = 1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation
