import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase prodAffineSpace productBoundaryIdeal IsDominatedByMonomials)
universe u

namespace StablePrincipalization
export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (dominatingPart LiesOver principalIdeal frameBoundaryIdeal IsSncDomain IsStableAdmissibleIdeal)

section
variable {Λ K₀ K : Type u} [CommRing Λ] [Field K₀] [Algebra Λ K₀] [Field K] [Algebra Λ K] [Algebra K₀ K]
  [IsScalarTower Λ K₀ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {F₀ : EquivariantBoundaryVariety Λ K₀ 0} (N? : Option ℕ) {l : ℕ}
  (X : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K)

def openMove : UntiltPointRel Vp Λ K t := fun P Q => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove N? X P Q true

abbrev pulledBoundaryIdeal : IdealSheaf Λ K := pullback X.F.X X.F.π

def IsChainDomain (V : PointSpace Λ K) : Prop :=
  (∃ W, X.F.IsBlowupModel W ∧ IsOpenSubspace V W) ∧ V.Nonempty ∧ (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pulledBoundaryIdeal X) R) ∧ X.F.G.IsCoveredByHomogeneousCharts V ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant Vp t N? X V

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
  (eqv : PointSpace Λ K → Prop) (κ : Type u) [Field κ] [CharP κ p]

def IsTowerLevel (V V' : PointSpace Λ K) (T I₀ I J : IdealSheaf Λ K) (D : ℕ) : Prop :=
  IsMonomialRadiusStable F om V T V I ∧ IsOpenSubspace V' (normalizedBlowup V I) ∧ F.G.IsCoveredByHomogeneousCharts V' ∧ (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) ∧
    1 ≤ D ∧ IsMonomialRadiusStable F om V T V J ∧ ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P = ballSupNorm F V T I₀ P ^ D

def EquivarianceIsPreserved : Prop :=
  ∀ (V V' : PointSpace Λ K) (T I : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    ((IsMonomialRadiusStable F om V T V I ∧ IsOpenSubspace V' (normalizedBlowup V I)) ∨
      (∃ m, IsCoherentIdeal V m ∧ F.G.IsHomogeneousIdeal V m ∧ (∀ R ∈ V, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) m R) ∧ V' = normalizedBlowup V m)) →
    F.G.IsCoveredByHomogeneousCharts V' → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) → eqv V'

def OpenMovesPreserveCenter : Prop :=
  ∀ (V T : _) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q, om P Q → ∃ R ∈ V, IsCenter P R ∧ IsCenter Q R

def RadiusHypothesisPersists : Prop :=
  MonicPolynomialsHaveRoots Vp → EquivarianceIsPreserved F om eqv → ∀ (V V' : PointSpace Λ K) (T I : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    ((IsMonomialRadiusStable F om V T V I ∧ IsOpenSubspace V' (normalizedBlowup V I)) ∨
      (∃ m, IsCoherentIdeal V m ∧ F.G.IsHomogeneousIdeal V m ∧ (∀ R ∈ V, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) m R) ∧ V' = normalizedBlowup V m)) →
    F.G.IsCoveredByHomogeneousCharts V' → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) → WindowHypotheses (p := p) F eqv V' (pullback V T) r₀

def BallComparisonForStableModel : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' : PointSpace Λ K) (T I : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    IsMonomialRadiusStable F om V T V I → IsOpenSubspace V' (normalizedBlowup V I) → F.G.IsCoveredByHomogeneousCharts V' → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V',
      (∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal true →
        InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V' P Q) ∧
      ∀ Q (r : NNReal) (b : Bool), r ≤ 1 → (b = false → r < 1) →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V') (AlgHom.id Λ K) P Q r b →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r b

def SchwarzBoundForTowerLevel : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' : PointSpace Λ K) (T I₀ I J : IdealSheaf Λ K) (r₀ D : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    F.IsAdmissibleIdeal V I₀ → IsTowerLevel F om V V' T I₀ I J D →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', (∀ R ∈ V', IsCenter P R → IsPrincipalAt (pullback V J) R) →
      (∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V' P Q → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q ≤ ballSupNorm F V T I₀ P) ∧
      ballSupNorm F V T I₀ P ≤
        max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ P) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P * sSup {t | ∃ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q ∧ t = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q})

def ConstancyPreservedByTowerLevel : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' : PointSpace Λ K) (T I₀ I J : IdealSheaf Λ K) (r₀ D : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    F.IsAdmissibleIdeal V I₀ → IsTowerLevel F om V V' T I₀ I J D →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsConstOnUnitBall F V V J P → IsConstOnUnitBall F V V I P) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', IsConstOnUnitBall F V V I₀ P →
      IsConstOnUnitBall F V V J P ∧ (∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V' P Q ↔ InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q) ∧ IsConstOnUnitBall F V' V I₀ P

def ExistsCommonStableModelOverOpen : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F → OpenMovesPreserveCenter F om eqv → ∀ (V₀ V₁ O' : PointSpace Λ K) (T I₀ I' J₀ J₁ : IdealSheaf Λ K) (r₀ D₀ D₁ : ℕ),
    WindowHypotheses (p := p) F eqv V₀ T r₀ → WindowHypotheses (p := p) F eqv V₁ T r₀ → ExistsStableIdealDominatingPower F om V₁ T →
    IsOpenSubspace O' V₀ → IsOpenSubspace O' V₁ → F.G.IsCoveredByHomogeneousCharts O' → F.IsAdmissibleIdeal V₀ I₀ → F.IsAdmissibleIdeal V₁ I₀ →
    IsMonomialRadiusStable F om V₀ T V₀ I' → 1 ≤ D₀ → IsMonomialRadiusStable F om V₀ T V₀ J₀ →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₀ J₀ P = ballSupNorm F V₀ T I₀ P ^ D₀) →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₀ I') O', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R ∧ IsPrincipalAt (pullback V₀ J₀) R) →
    1 ≤ D₁ → IsMonomialRadiusStable F om V₁ T V₁ J₁ →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ J₁ P = ballSupNorm F V₁ T I₀ P ^ D₁) →
    ∃ J'', IsMonomialRadiusStable F om V₁ T V₁ J'' ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₁ J'') O' = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₀ I') O' ∧
      ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₁ J'') O', IsPrincipalAt (pullback V₁ J₁) R

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop)
  (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} (t : Fin m → Λ)

def ExistsStableIdealOfGoodOpen : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F → ∀ V W : PointSpace Λ K, F.IsBlowupModel W → IsOpenSubspace V W → V.Nonempty →
    F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) → eqv V → ∃ s, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal F stab s ∧ IsOpenSubspace V (normalizedBlowup F.X s)

def ExistsStableLogBlowupPrincipalizing : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F → ∀ s J : IdealSheaf Λ K, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal F stab s → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal F stab J →
    ∃ s' m : IdealSheaf Λ K, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal F stab s' ∧
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s) m ∧ F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s) m ∧
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) m R) ∧
    IsOpenSubspace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s) m) (normalizedBlowup F.X s') ∧
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s) m, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) ∧
    (∀ w ∈ F.normSphere, IsDominatedByMonomials F s J w → ∃ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s) m, w.IsCentredAt R ∧ IsPrincipalAt (pullback F.X J) R) ∧
    ∀ w ∈ F.normSphere, (∃ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F s, w.IsCentredAt R) → IsDominatedByMonomials F s s' w ∧ IsDominatedByMonomials F s' s w

end

section
variable {Λ K₀ K : Type u} [CommRing Λ] [Field K₀] [Algebra Λ K₀] [Field K] [Algebra Λ K] [Algebra K₀ K]
  [IsScalarTower Λ K₀ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {F₀ : EquivariantBoundaryVariety Λ K₀ 0} (N? : Option ℕ) {l : ℕ}
  (X : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K)

def EquivariancePreservedForChain : Prop := MonicPolynomialsHaveRoots Vp → EquivarianceIsPreserved X.F (openMove Vp t N? X) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant Vp t N? X)

end
end StablePrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
