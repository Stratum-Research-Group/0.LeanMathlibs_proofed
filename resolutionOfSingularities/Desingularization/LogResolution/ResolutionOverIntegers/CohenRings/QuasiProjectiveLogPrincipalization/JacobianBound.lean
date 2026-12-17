import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase prodAffineSpace productBoundaryIdeal IsDominatedByMonomials)
universe u

namespace StablePrincipalization
export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (preimageOver IsRadiusTorsorVariable radiusTorsor IsUnitRadiusQuotient descent IsSncInvariantOpen TorsorOpenInPulledModel DescentOpenOfOpen DescentOpenInLogBlowup)

def RadiusExponentLargeEnough {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (r₀ : ℕ) :
    Prop :=
  ∀ W, F.IsBlowupModel W → ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → ∀ δ : ℕ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ → 4 * δ + 1 ≤ r₀

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
variable (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop) (eqv₂ : PointSpace Λ K₂ → Prop)
variable (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} (t : Fin m → Λ)

def RadiusTorsorResolutionIsDomain : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (r₀ : ℕ) (T : K₂), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain F eqv V → Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀ → RadiusExponentLargeEnough p F₂ r₀ →
    ∃ (V₀ : PointSpace Λ K₂) (m : IdealSheaf Λ K₂), IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) m ∧ F₂.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) m ∧
      (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F₂) m R) ∧ V₀ = normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) m ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain F₂ eqv₂ V₀ ∧
      WindowHypotheses (p := p) F₂ eqv₂ V₀ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal T) r₀ ∧
      ∀ w ∈ F.tube V ∩ F.normSphere, ∃ w₂ ∈ F₂.tube V₀ ∩ F₂.normSphere, w₂.RestrictsTo w

def DescentFromRadiusTorsor : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F → ∀ (T : K₂) (r₀ : ℕ) (VL : PointSpace Λ K₂), 0 < r₀ →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain F₂ eqv₂ VL → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsUnitRadiusQuotient F T r₀ VL →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.descent F₂ r₀ VL, IsLogRegularPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) ∧ eqv (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.descent F₂ r₀ VL) ∧
    (∃ s, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal F stab s ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.descent F₂ r₀ VL) (normalizedBlowup F.X s)) ∧
    ∀ I : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X I → (∀ R ∈ VL, IsPrincipalAt (pullToExtension F.X I) R) →
      ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.descent F₂ r₀ VL, IsPrincipalAt (pullback F.X I) R

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

noncomputable def jacobianDet {n n' : ℕ} (h : n = n') (E : Fin n → MvPowerSeries (Fin n') (WittVector p O)) :
    WittVector p O :=
  Matrix.det (Matrix.of fun i k : Fin n => MvPowerSeries.coeff (Finsupp.single (Fin.cast h k) 1) (E i))

def IsJacobianNormAt (π : IdealSheaf Λ K) (V W : PointSpace Λ K) (P : UntiltPoint Vp Λ K t) (m : ℝ) : Prop :=
  ∃ (c : ZariskiChart p π V) (c' : ZariskiChart p π W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
    (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O)
    (J' : c'.S →+* MvPowerSeries (Fin c'.n) (WittVector p O))
    (E : Fin c.n → MvPowerSeries (Fin c'.n) (WittVector p O)),
    c.A ≤ c'.A ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c' (AlgHom.id Λ K) P j' τ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c'.C j' J' ∧
    (∀ i, MvPowerSeries.constantCoeff (E i) = 0) ∧
    (∀ i, J' (L.Φ (c.C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (c.C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (c.C.logFactor i))) * E i) ∧
    m = (untiltNorm Vp (j' (c'.C.definingEquation p)) (jacobianDet h E) : ℝ)

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent in
def JacobianIsInvertibleMonomialIdeal : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    (∃ Jc, IsInvertibleMonomialIdeal F W Jc ∧ ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W Jc P)) ∧
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ a b, IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P b → a = b) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ a, IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → a ≤ 1

def BallLemmaForJacobian : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncInvariantOpen F V → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ a, IsJacobianNormAt Vp t (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V W P a → ∀ Q,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (a ^ 2).toNNReal true →
        InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) W P Q ∧ ∀ r : ℝ, 0 < a →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal false →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q (r / a).toNNReal false

end

section
variable {Λ K₀ : Type u} [CommRing Λ] [Field K₀] [Algebra Λ K₀]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K₀} (Tw : CubeTower B.F)

def pullbackAlongTower : (i : ℕ) → IdealSheaf Λ (Tw.Kf 0) → IdealSheaf Λ (Tw.Kf i)
  | 0 => fun J => J
  | i + 1 => fun J => pullToExtension (Tw.X' i).F.X (pullbackAlongTower i J)

open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization in
def restrictToBase : (i : ℕ) → LocalSeminorm Λ (Tw.Kf i) → LocalSeminorm Λ (Tw.Kf 0)
  | 0 => fun w => w
  | i + 1 => fun w => restrictToBase i (restrictToSubfield (K := Tw.Kf i) w)

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) {m : ℕ} {t : Fin m → Λ}
  (om : UntiltPointRel Vp Λ K₂ t) (eqv : PointSpace Λ K → Prop) (eqv₂ : PointSpace Λ K₂ → Prop) (κ : Type u) [Field κ] [CharP κ p]

def GrowthTransfersToRadiusTorsor : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (If : IdealSheaf Λ K) (mm : IdealSheaf Λ K₂) (P : UntiltPoint Vp Λ K t)
    (P' : UntiltPoint Vp Λ K₂ t) (c : ℝ), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain F eqv V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) mm → (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F₂) R) → IsCoherentIdeal F.X If →
    P ∈ boundaryPoints F V → OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P → P' ∈ boundaryPoints F₂ (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) mm) →
    P'.seminorm T ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P →
    OrderReductionOnBalls.IdealNormGrowsLinearlyOnBalls (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V (pullback F.X If) P c → OrderReductionOnBalls.IdealNormGrowsLinearlyOnBalls (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F₂) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor F V r₀ T) mm) (pullToExtension F.X If) P' c

def OrderAtEndOfTower : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → EquivarianceIsPreserved F₂ om eqv₂ → ∀ (V : ℕ → PointSpace Λ K₂) (I J : ℕ → IdealSheaf Λ K₂)
    (D : ℕ → ℕ) (T If : IdealSheaf Λ K₂) (r₀ M M' L : ℕ), WindowHypotheses (p := p) F₂ eqv₂ (V 0) T r₀ →
    IsCoherentIdeal F₂.X If → F₂.G.IsHomogeneousIdeal F₂.X If → (∀ R ∈ F₂.X, ∃ f ∈ R, f ≠ 0 ∧ If R = spanIn R {f}) →
    r₀ * M' + 1 ≤ L → r₀ * M' + L < r₀ * M →
    (∀ j < L, IsTowerLevel F₂ om (V j) (V (j + 1)) (pullback (V 0) T) (pullback F₂.X (idealAdd If (idealPow F₂.π M))) (I j) (J j) (D j)) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ (V L), (∀ j < L, ∀ R ∈ V (j + 1), IsCenter P R → IsPrincipalAt (pullback (V j) (J j)) R) →
      OrderReductionOnBalls.IdealNormGrowsLinearlyOnBalls (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F₂) (V 0) (pullback F₂.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X F₂.π P ^ M') → OrderReductionOnBalls.IsMonomialTimesVanishingParameterAt F₂ (V L) If P

end

end StablePrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
