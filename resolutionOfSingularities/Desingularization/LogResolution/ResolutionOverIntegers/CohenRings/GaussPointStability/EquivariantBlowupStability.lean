import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

variable (Λ : Type u) [CommRing Λ]

def IsEquivariantOfStableOnBlowup [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf Λ K') (U : PointSpace Λ K'), X'.F.IsAdmissibleIdeal X'.F.X J → IsOpenSubspace U (normalizedBlowup X'.F.X J) → U.Nonempty →
    X'.F.G.IsCoveredByHomogeneousCharts U → (∀ R ∈ U, IsLogRegular (pullback X'.F.X X'.F.π) R) → IsStableOn V t N? X' X'.F.X U J →
    IsEquivariant V t N? X' U ∧ ((∀ R ∈ U, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) →
      ∀ P ∈ untiltTube (V := V) (t := t) X'.F U, ∀ Q, IsMove N? X' P Q true →
        InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := U) (AlgHom.id Λ K') P Q 1 true)

def IsEquivariantOfStableOnEquivariantBlowup [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (W₁ U₁ U : PointSpace Λ K') (J : IdealSheaf Λ K'), X'.F.IsBlowupModel W₁ → IsOpenSubspace U₁ W₁ → X'.F.G.IsCoveredByHomogeneousCharts U₁ →
    IsEquivariant V t N? X' U₁ →
    X'.F.IsAdmissibleIdeal U₁ J → IsOpenSubspace U (normalizedBlowup U₁ J) → U.Nonempty → X'.F.G.IsCoveredByHomogeneousCharts U →
    (∀ R ∈ U, IsLogRegular (pullback X'.F.X X'.F.π) R) → IsStableOn V t N? X' U₁ U J → IsEquivariant V t N? X' U

def MonomialIdealStableOnEquivariant : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (mt : ℕ) (t : Fin mt → Λ), MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : EquivariantBoundaryVariety Λ K 0) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀ l K'), F₀.p = p → IsBase F₀ N? →
  ∀ (W U : PointSpace Λ K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t N? X' U →
    (∀ m, IsCoherentIdeal U m → X'.F.G.IsHomogeneousIdeal U m → IsCosupportedIn U m (pullback X'.F.X X'.F.π) →
      (∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) → IsStableOn V t N? X' U U m) ∧
    ∀ U₀ m, IsOpenSubspace U₀ U → U₀.Nonempty → X'.F.G.IsCoveredByHomogeneousCharts U₀ → (∀ R ∈ U, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) →
      IsCoherentIdeal U₀ m → X'.F.G.IsHomogeneousIdeal U₀ m → IsCosupportedIn U₀ m (pullback X'.F.X X'.F.π) →
      (∀ R ∈ U₀, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) → IsStableOn V t N? X' U U (extendByClosure U₀ m)

def PulledIdealContainingBoundaryPowerStable [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (N : ℕ) (J : IdealSheaf Λ K), N? = some N → IsCoherentIdeal F₀.X J → (∀ R ∈ F₀.X, (idealPow F₀.π (N - 1) R : Set K) ⊆ J R) →
    IsStableOn V t N? X' X'.F.X X'.F.X (pullToExtension F₀.X J) ∧
    ∀ P Q : UntiltPoint V Λ K' t, IsMove N? X' P Q false → untiltIdealNorm X'.F.X (pullToExtension F₀.X J) Q = untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P

def StableClosedUnderMulAddIntegralClosure : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (mt : ℕ) (t : Fin mt → Λ), MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : EquivariantBoundaryVariety Λ K 0) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀ l K'), F₀.p = p → IsBase F₀ N? →
  ∀ (W U : PointSpace Λ K') (J J' : IdealSheaf Λ K'), X'.F.IsBlowupModel W → IsOpenSubspace U W →
    IsStableOn V t N? X' W U J → IsStableOn V t N? X' W U J' →
    IsStableOn V t N? X' W U (idealMul J J') ∧ IsStableOn V t N? X' W U (idealAdd J J') ∧ IsStableOn V t N? X' W U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.integralClosureIdeal J)

def EquivariantClosedUnderOpenAndMonomialBlowupOverBase [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (W U : PointSpace Λ K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t N? X' U →
    (∀ U', IsOpenSubspace U' U → X'.F.G.IsCoveredByHomogeneousCharts U' → IsEquivariant V t N? X' U') ∧
    ∀ m, IsCoherentIdeal U m → X'.F.G.IsHomogeneousIdeal U m → (∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) →
      IsEquivariant V t N? X' (normalizedBlowup U m)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
