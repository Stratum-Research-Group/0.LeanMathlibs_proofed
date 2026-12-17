import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SupremumAsIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

def WindowPremises {Λ : Type u} [CommRing Λ] {p : ℕ} [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} (t : Fin m → Λ)
    {K : Type u} [Field K] [Algebra Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) : Prop :=
  F.p = p ∧ BoundaryContainsParameters F t ∧ BoundedSeminormsArePullbacks Vp κ ∧ UntiltFieldIsValued Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp ∧ TubeCoveredByUntiltPoints Vp t F ∧ MonicPolynomialsHaveRoots Vp

section
variable (Λ : Type u) [CommRing Λ]

def BlowupOffBoundaryIsSncPrincipal : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
  (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ I J, IsCoherentIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ R ∈ normalizedBlowup V I, (1 : K) ∈ pullback F.X F.π R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def OpenBallShadowExists : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal true →
    ∃ Q' ∈ boundaryPoints (Vp := Vp) (t := t) F V, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q' (untiltIdealNorm V T P).toNNReal true ∧
      ∀ J, IsCoherentIdeal V J → untiltIdealNorm V J Q = untiltIdealNorm V J Q'

def SupremumConstantOnClosedBall : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ I, IsCoherentIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q,
    InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
    ballSupNorm F V T I Q = ballSupNorm F V T I P

def SupremumIsPowerOfHomogeneousIdealNorm : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ → IsBoundaryNonemptyConnected F V →
  ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) →
    ∃ (D : ℕ) (J : IdealSheaf Λ K), 1 ≤ D ∧ IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J P = ballSupNorm F V T I P ^ D

def UntiltIdealNormLeSupremum : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ J₁, IsCoherentIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J₁ P ≤ ballSupNorm F V T J₁ P

def SupremumEqIdealNormOfMoveClosedSet : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
  ∀ TTT : Set (UntiltPoint Vp Λ K t), TTT ⊆ boundaryPoints F V →
    (∀ P ∈ TTT, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsMonomialRadiusMove F om V T P Q → Q ∈ TTT ∧ untiltIdealNorm V J₁ Q = untiltIdealNorm V J₁ P) →
    ∀ P ∈ TTT, ballSupNorm F V T J₁ P = untiltIdealNorm V J₁ P

def HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → ∀ R ∈ normalizedBlowup V I,
    (1 : K) ∈ pullback F.X F.π R ∨ ∃ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm F.X F.π P = Real.exp (-1) ∧ IsCenter P R
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
