import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor IsUnitRadiusQuotient descent)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent (IsHomogeneousCosupported)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (blowupLogRegularLocus)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
universe u

namespace TorusFrameHypotheses

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsPerfectValuationWithBigResidue : Prop :=
  ∃ (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (Vp : PerfectCompleteValuation p O),
    MonicPolynomialsHaveRoots Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp

def ExistsRadiusTorsor : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ r₀ : ℕ, 0 < r₀ → ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra Λ K₂) (_ : Algebra K K₂)
      (_ : IsScalarTower Λ K K₂) (_ : FaithfulSMul Λ K₂) (F₂ : EquivariantBoundaryVariety Λ K₂ 1) (T : K₂), IsRadiusTorsorVariable F.toEquivariantBoundaryVariety F₂ T r₀

def FunctionFieldTrdegFinite : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F →
    Algebra.trdeg Λ K < Cardinal.aleph0

def NonemptyQuasiProjectiveSections : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F →
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F.toEquivariantBoundaryVariety)

end

section
variable (Λ : Type u) [CommRing Λ]

def RadiusTorsorDominatesBase : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (V : PointSpace Λ K), 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → IsSncDomain F (fun _ => True) V →
    ∀ R' ∈ radiusTorsor F V r₀ T, ∃ R ∈ V, Dominates (comapBase (K := K) R') R

def RadiusQuotientIsUnitOverTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (V : PointSpace Λ K₂), 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F₂.X →
    (∀ R ∈ V, IsLocalSubalgebra R) → IsUnitRadiusQuotient F T r₀ V

def ExistsCenterInDescent : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (V₁ O' : PointSpace Λ K₂) (w₂ : LocalSeminorm Λ K₂) (w : LocalSeminorm Λ K), 0 < r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → IsRadiusTorsorVariable F F₂ T r₀ →
    IsSncDomain F₂ (fun _ => True) V₁ → IsUnitRadiusQuotient F T r₀ V₁ → IsOpenSubspace O' V₁ → F₂.G.IsCoveredByHomogeneousCharts O' → w₂ ∈ F₂.normSphere →
    (∃ R ∈ O', w₂.IsCentredAt R) → w₂.RestrictsTo w → ∃ R ∈ descent (K := K) F₂ r₀ O', w.IsCentredAt R

end

section
variable (Λ : Type u) [CommRing Λ] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {nt : ℕ} (t : Fin nt → Λ)

def ConstOnUnitBallOfDominatedByMonomials : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (s J m : IdealSheaf Λ K)
    (w : LocalSeminorm Λ K) (P : UntiltPoint Vp Λ K t), F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J →
    IsCoherentIdeal (blowupLogRegularLocus F s) m → F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s) m → (∀ R ∈ blowupLogRegularLocus F s, IsMonomialIdealAt (frameBoundaryIdeal F) m R) →
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → w ∈ F.normSphere → IsDominatedByMonomials F s J w → P.LiesOver w →
    P ∈ boundaryPoints (Vp := Vp) (t := t) F (normalizedBlowup (blowupLogRegularLocus F s) m) →
    IsConstOnUnitBall F (normalizedBlowup (blowupLogRegularLocus F s) m) (normalizedBlowup (blowupLogRegularLocus F s) m) (pullback F.X J) P

def ConstOnUnitBallOfPrincipal : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (W V : PointSpace Λ K)
    (J : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (R : Subalgebra Λ K), F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    F.IsAdmissibleIdeal F.X J → P ∈ boundaryPoints (Vp := Vp) (t := t) F V → R ∈ V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → IsPrincipalAt (pullback F.X J) R →
    IsConstOnUnitBall F V V (pullback F.X J) P

def ConstOnUnitBallOfRadiusTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (V : PointSpace Λ K) (m₀ : IdealSheaf Λ K₂) (J : IdealSheaf Λ K) (w : LocalSeminorm Λ K) (w₂ : LocalSeminorm Λ K₂) (P₂ : UntiltPoint Vp Λ K₂ t),
    0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → IsSncDomain F (fun _ => True) V →
    IsCoherentIdeal (radiusTorsor F V r₀ T) m₀ → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) m₀ →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) m₀ R) → (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    F.IsAdmissibleIdeal F.X J → w ∈ F.normSphere → w₂ ∈ F₂.normSphere → w₂.RestrictsTo w →
    (∀ P : UntiltPoint Vp Λ K t, P.LiesOver w → P ∈ boundaryPoints (Vp := Vp) (t := t) F V → IsConstOnUnitBall F V V (pullback F.X J) P) →
    P₂.LiesOver w₂ → P₂ ∈ boundaryPoints (Vp := Vp) (t := t) F₂ (normalizedBlowup (radiusTorsor F V r₀ T) m₀) →
    IsConstOnUnitBall F₂ (normalizedBlowup (radiusTorsor F V r₀ T) m₀) (normalizedBlowup (radiusTorsor F V r₀ T) m₀) (pullToExtension F.X J) P₂

end

section
variable (Λ : Type u) [CommRing Λ]

def PullToExtensionIsAdmissible : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (J : IdealSheaf Λ K), IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → F.IsAdmissibleIdeal F.X J →
    F₂.IsAdmissibleIdeal F₂.X (pullToExtension F.X J) ∧
      ∀ S : Subalgebra Λ K₂, IsLocalSubalgebra S → (∃ R ∈ F₂.X, Dominates S R) → pullback F₂.X (pullToExtension F.X J) S = pullToExtension F.X J S

end

section
variable (Λ : Type u) [CommRing Λ] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {nt : ℕ} (t : Fin nt → Λ)

def ExistsBoundaryPowLeOnRadiusTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (J : IdealSheaf Λ K), IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → F.IsAdmissibleIdeal F.X J →
    ∃ M : ℕ, ∀ W V : PointSpace Λ K₂, F₂.IsBlowupModel W → IsOpenSubspace V W →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X F₂.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullToExtension F.X J) P

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def StableExtensionOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → ExistsStableIdealOfGoodOpen Vp F (IsHomogeneousCosupported F) (fun _ => True) κ t

def LogRegularStepOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → (∀ R ∈ F.X, IsPrincipalAt F.π R) → ExistsStableLogBlowupPrincipalizing Vp F (IsHomogeneousCosupported F) κ t

def DescentOnTorusFrames : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → DescentFromRadiusTorsor Vp F F₂ (IsHomogeneousCosupported F) (fun _ => True) (fun _ => True) κ t

def ExistsBlowupTowerOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → ExistsBlowupTowerOfStablePullback (Vp := Vp) (t := t) F (fun _ _ => False) (IsHomogeneousCosupported F) (fun _ => True)

def PrincipalAtTowerTopOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → PrincipalAtTowerTop (Vp := Vp) (t := t) F (fun _ _ => False) (fun _ => True) κ

def ConstancyPreservedOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → ConstancyPreservedByTowerLevel (Vp := Vp) (t := t) F (fun _ _ => False) (fun _ => True)

end

end TorusFrameHypotheses
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
