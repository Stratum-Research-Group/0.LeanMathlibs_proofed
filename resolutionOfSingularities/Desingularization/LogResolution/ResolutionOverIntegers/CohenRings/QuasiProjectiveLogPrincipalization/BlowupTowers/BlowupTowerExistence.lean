import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (ExistsDominatingIdealOnSphere StableOfEqOn)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsDominatingIdealOnSphereOfInvertible : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ExistsDominatingIdealOnSphere F.toEquivariantBoundaryVariety
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
  (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop) (κ : Type u) [Field κ] [CharP κ p]

def StablePullbackOnBlowupOpen : Prop :=
  ∀ (V V' : PointSpace Λ K) (T I J : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ → IsMonomialRadiusStable F om V T V I →
    IsOpenSubspace V' (normalizedBlowup V I) → stab V J → stab V' (pullback V J)

def ExistsBlowupTowerOfStablePullback : Prop :=
  MonicPolynomialsHaveRoots Vp → WindowPropertiesWithoutLevelIdeals F om stab eqv → EquivarianceIsPreserved F om eqv → StablePullbackOnBlowupOpen F om stab eqv → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableOfEqOn stab →
    ∀ (V : PointSpace Λ K) (T I₀ : IdealSheaf Λ K) (r₀ L : ℕ), WindowHypotheses (p := p) F eqv V T r₀ → stab V I₀ → F.IsAdmissibleIdeal V I₀ →
    ∃ (Vs : ℕ → PointSpace Λ K) (Is Js : ℕ → IdealSheaf Λ K) (Ds : ℕ → ℕ), Vs 0 = V ∧
      (∀ i ≤ L, WindowHypotheses (p := p) F eqv (Vs i) (pullback V T) r₀) ∧
      ∀ i < L, IsTowerLevel F om (Vs i) (Vs (i + 1)) (pullback V T) (pullback V I₀) (Is i) (Js i) (Ds i) ∧
        Vs (i + 1) = normalizedBlowup (Vs i) (Is i) ∧ (∀ R ∈ Vs (i + 1), IsPrincipalAt (pullback (Vs i) (Js i)) R) ∧
        ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (Vs i), IsConstOnUnitBall F (Vs i) (Vs i) (Js i) P → IsConstOnUnitBall F (Vs i) (Vs i) (Is i) P

def PrincipalAtTowerTop : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → EquivarianceIsPreserved F om eqv → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ)
    (T I₀ : IdealSheaf Λ K) (r₀ M L : ℕ), WindowHypotheses (p := p) F eqv (V 0) T r₀ → F.IsAdmissibleIdeal (V 0) I₀ →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V 0), untiltIdealNorm F.X F.π P ^ M ≤ untiltIdealNorm (V 0) I₀ P) → r₀ * M + 1 ≤ L →
    (∀ i < L, IsTowerLevel F om (V i) (V (i + 1)) (pullback (V 0) T) (pullback (V 0) I₀) (I i) (J i) (D i)) →
    (∀ i < L, ∀ R ∈ V (i + 1), IsPrincipalAt (pullback (V i) (J i)) R) →
    ∀ R ∈ V L, IsPrincipalAt (pullback (V 0) I₀) R
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
