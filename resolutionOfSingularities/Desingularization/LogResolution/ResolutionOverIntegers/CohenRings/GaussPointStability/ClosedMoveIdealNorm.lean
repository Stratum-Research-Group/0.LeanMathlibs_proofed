import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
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

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (Y : PointSpace k K') (J : IdealSheaf k K'),
    (Y = X'.F.X ∨ ∃ W₁, X'.F.IsBlowupModel W₁ ∧ IsOpenSubspace Y W₁ ∧ X'.F.G.IsCoveredByHomogeneousCharts Y ∧ IsEquivariant V t N? X' Y) → X'.F.IsAdmissibleIdeal Y J →
    ∀ (P : UntiltPoint V k K' t) (R : Subalgebra k K'), P ∈ untiltTube X'.F X'.F.X → R ∈ normalizedBlowup Y J → IsCenter P R →
    (∀ Q, IsMove N? X' P Q true → untiltIdealNorm Y J Q = untiltIdealNorm Y J P) →
    ∀ Q, IsMove N? X' P Q true → HasSameGeometricCenter P Q R ∧ ∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, Q.seminorm m = P.seminorm m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesInOpenUnitBall [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (U : PointSpace k K'), X'.F.IsAdmissibleIdeal X'.F.X J → IsOpenSubspace U (normalizedBlowup X'.F.X J) →
    (∀ R ∈ U, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) →
    ∀ P ∈ untiltTube (V := V) (t := t) X'.F U, (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
    ∀ Q, IsMove N? X' P Q true → InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := U) (AlgHom.id k K') P Q 1 true

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveIdealNormLe [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (N : ℕ) (J : IdealSheaf k K), N? = some N → IsCoherentIdeal F₀.X J → ∀ P Q : UntiltPoint V k K' t, IsMove N? X' P Q false →
    untiltIdealNorm X'.F.X (pullToExtension F₀.X J) Q ≤ max (untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P) (untiltIdealNorm X'.F.X X'.F.π P ^ N)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSymm [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ N : ℕ, N? = some N → ∀ P Q : UntiltPoint V k K' t, IsMove N? X' P Q false → IsMove N? X' Q P false

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryNormPowLeIdealNorm : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (mt : ℕ) (t : Fin mt → k), UntiltFieldIsValued V →
  ∀ (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (N : ℕ) (J : IdealSheaf k K), IsBase F₀ (some N) → IsCoherentIdeal F₀.X J →
    (∀ R ∈ F₀.X, (idealPow F₀.π (N - 1) R : Set K) ⊆ J R) → ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    untiltIdealNorm X'.F.X X'.F.π P ^ (N - 1) ≤ untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
