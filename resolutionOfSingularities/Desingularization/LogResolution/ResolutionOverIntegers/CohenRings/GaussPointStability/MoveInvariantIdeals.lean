import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMovesAsBallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesEqUnitBallPointsOfBlowup [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (P : UntiltPoint V k K' t) (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ untiltTube X'.F X'.F.X →
    R ∈ normalizedBlowup X'.F.X J → IsCenter P R → (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
  ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})),
    V.v π₀ < 1 ∧
    (∃ ψ₀, IsOpenUnitBallPoint V 0 ψ₀ ∧ CorrespondsToBallPoint R ι P ψ₀) ∧
    (∀ Q, IsMove N? X' P Q true → ∃ ε ψ, IsOpenUnitBallPoint V ε ψ ∧ CorrespondsToBallPoint R ι Q ψ) ∧
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ pointAndOpenMoves N? X' P, CorrespondsToBallPoint R ι Q ψ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsMoveInvariantIdealOfStableOpen [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (Y W₁ : PointSpace k K') (J : IdealSheaf k K'), X'.F.IsBlowupModel W₁ → IsOpenSubspace Y W₁ → X'.F.G.IsCoveredByHomogeneousCharts Y →
    IsEquivariant V t N? X' Y → X'.F.IsAdmissibleIdeal Y J →
    ∀ (P : UntiltPoint V k K' t) (R : Subalgebra k K'), P ∈ untiltTube X'.F X'.F.X → R ∈ normalizedBlowup Y J → IsCenter P R →
    (∀ Q, IsMove N? X' P Q true → untiltIdealNorm Y J Q = untiltIdealNorm Y J P) →
    ∃ J' : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J' ∧ R ∈ normalizedBlowup X'.F.X J' ∧
      ∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J' Q = untiltIdealNorm X'.F.X J' P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
