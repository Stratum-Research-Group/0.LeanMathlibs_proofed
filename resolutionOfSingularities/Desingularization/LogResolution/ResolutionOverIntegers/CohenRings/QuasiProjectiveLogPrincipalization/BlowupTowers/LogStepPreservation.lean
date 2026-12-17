import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} {r₀ : ℕ} (D : RadiusTorsorFrame T i r₀) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  {m : ℕ} (t : Fin m → k)

def IsStableOnRadiusTorsor (J : IdealSheaf k D.K₂) : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) D.X2 D.X2.F.X D.X2.F.X J

def IsMutuallyConstant (Va Vb : PointSpace k D.K₂) (w₂ : LocalSeminorm k D.K₂) : Prop :=
  ∀ P : UntiltPoint V k D.K₂ t, P.LiesOver w₂ → P ∈ boundaryPoints (Vp := V) (t := t) D.X2.F Va ∧ P ∈ boundaryPoints (Vp := V) (t := t) D.X2.F Vb ∧
    ∀ J : IdealSheaf k D.K₂, D.X2.F.IsAdmissibleIdeal D.X2.F.X J → IsStableOnRadiusTorsor D V t J →
      ((∀ R ∈ Vb, IsPrincipalAt (pullback D.X2.F.X J) R) → IsConstOnUnitBall D.X2.F Va Va (pullback D.X2.F.X J) P) ∧
      ((∀ R ∈ Va, IsPrincipalAt (pullback D.X2.F.X J) R) → IsConstOnUnitBall D.X2.F Vb Vb (pullback D.X2.F.X J) P)

def IsEquivariantSncDomain (W : PointSpace k D.K₂) : Prop :=
  (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) ∧ D.X2.F.G.IsCoveredByHomogeneousCharts W ∧ (∀ R ∈ W, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) ∧ IsTorsorEquivariant D V t W

def HasCenterStepBlowup (I : IdealSheaf k (T.Kf i)) : Prop :=
  ∀ Vb W : PointSpace k D.K₂, IsTowerLevel D V t I Vb W →
    ∃ (I' J : IdealSheaf k D.K₂) (Dx : ℕ),
      StablePrincipalization.IsTowerLevel D.X2.F (torsorOpenMoves D V t) W (normalizedBlowup W I') (pullback Vb (radiusVarIdeal D)) (pullback Vb (pullToTorsor D I)) I' J Dx ∧
      (∀ R ∈ normalizedBlowup W I', IsPrincipalAt (pullback W J) R) ∧
      (∀ P ∈ boundaryPoints (Vp := V) (t := t) D.X2.F W, IsConstOnUnitBall D.X2.F W W J P → IsConstOnUnitBall D.X2.F W W I' P) ∧
      ∀ w₂ ∈ D.X2.F.normSphere, (∃ R ∈ W, w₂.IsCentredAt R) → ∃ R ∈ normalizedBlowup W I', w₂.IsCentredAt R

def LeafStepAt (I ψn ψd : IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) : Prop :=
  ∀ (Vb₀ W₀ Vb W Oc : PointSpace k D.K₂) (I' J₀ : IdealSheaf k D.K₂) (D₀ : ℕ) (Ul : Set (LocalSeminorm k (T.Kf i)))
    (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) (x' x : ℝ),
    IsTowerLevel D V t I Vb₀ W₀ → IsTowerLevel D V t I Vb W →
    (∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψn)) R ∧ IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψd)) R) →
    IsOpenSubspace Oc W₀ → IsOpenSubspace Oc W → D.X2.F.G.IsCoveredByHomogeneousCharts Oc →
    StablePrincipalization.IsTowerLevel D.X2.F (torsorOpenMoves D V t) W₀ (normalizedBlowup W₀ I') (pullback Vb₀ (radiusVarIdeal D)) (pullback Vb₀ (pullToTorsor D I)) I' J₀ D₀ →
    (∀ R ∈ normalizedBlowup W₀ I', IsPrincipalAt (pullback W₀ J₀) R) →
    (∀ w ∈ Ul, lift w ∈ D.X2.F.normSphere ∧ (lift w).RestrictsTo w) →
    (∀ w ∈ Ul, ∃ R ∈ W, (lift w).IsCentredAt R) →
    (∀ w ∈ Ul, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x → ∃ R ∈ Oc, (lift w).IsCentredAt R) → x' < x →
    ∃ (Il Jl : IdealSheaf k D.K₂) (Dl : ℕ) (W' : PointSpace k D.K₂),
      StablePrincipalization.IsTowerLevel D.X2.F (torsorOpenMoves D V t) W W' (pullback Vb (radiusVarIdeal D)) (pullback Vb (pullToTorsor D I)) Il Jl Dl ∧
      (∀ R ∈ W', IsPrincipalAt (pullback W Jl) R) ∧ (∀ w ∈ Ul, ∃ R ∈ W', (lift w).IsCentredAt R) ∧
      ∀ w ∈ Ul, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x' → IsMutuallyConstant D V t (normalizedBlowup W₀ I') W' (lift w)

def EqualisationAt : Prop :=
  ∀ (n : ℕ) (Vc : PointSpace k D.K₂) (Wl : Fin n → PointSpace k D.K₂) (S : Fin n → Set (LocalSeminorm k D.K₂)),
    IsEquivariantSncDomain D V t Vc → (∀ l, IsEquivariantSncDomain D V t (Wl l)) →
    (∀ l, ∀ w₂ ∈ S l, w₂ ∈ D.X2.F.normSphere ∧ (∃ R ∈ Vc, w₂.IsCentredAt R) ∧ (∃ R ∈ Wl l, w₂.IsCentredAt R) ∧
      IsMutuallyConstant D V t Vc (Wl l) w₂) →
    ∃ (mm₀ : IdealSheaf k D.K₂) (mm : Fin n → IdealSheaf k D.K₂) (Oc : Fin n → PointSpace k D.K₂),
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.IsRegularLogBlowupStep D.X2.F Vc (normalizedBlowup Vc mm₀) mm₀ ∧ ∀ R ∈ normalizedBlowup Vc mm₀, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) ∧
      (∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.IsRegularLogBlowupStep D.X2.F (Wl l) (normalizedBlowup (Wl l) (mm l)) (mm l) ∧
        ∀ R ∈ normalizedBlowup (Wl l) (mm l), IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) ∧
      ∀ l, IsOpenSubspace (Oc l) (normalizedBlowup Vc mm₀) ∧ IsOpenSubspace (Oc l) (normalizedBlowup (Wl l) (mm l)) ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (Oc l) ∧
        ∀ w₂ ∈ S l, ∃ R ∈ Oc l, w₂.IsCentredAt R

def PreservedByLogStep (I : IdealSheaf k (T.Kf i)) : Prop :=
  ∀ (Vb W W' : PointSpace k D.K₂) (I₁ J : IdealSheaf k D.K₂) (Dx : ℕ), IsTowerLevel D V t I Vb W →
    StablePrincipalization.IsTowerLevel D.X2.F (torsorOpenMoves D V t) W W' (pullback Vb (radiusVarIdeal D)) (pullback Vb (pullToTorsor D I)) I₁ J Dx →
    IsEquivariantSncDomain D V t W' ∧ ∀ mm : IdealSheaf k D.K₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.IsRegularLogBlowupStep D.X2.F W' (normalizedBlowup W' mm) mm →
      (∀ R ∈ normalizedBlowup W' mm, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) →
      IsTowerLevel D V t I Vb (normalizedBlowup W' mm) ∧
      (∀ J' : IdealSheaf k D.K₂, (∀ R ∈ W', IsPrincipalAt (pullback W J') R) → ∀ R ∈ normalizedBlowup W' mm, IsPrincipalAt (pullback W J') R) ∧
      (∀ J' : IdealSheaf k D.K₂, (∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X J') R) →
        ∀ R ∈ normalizedBlowup W' mm, IsPrincipalAt (pullback D.X2.F.X J') R) ∧
      ∀ w₂ ∈ D.X2.F.normSphere, (∃ R ∈ W', w₂.IsCentredAt R) → ∃ R ∈ normalizedBlowup W' mm, w₂.IsCentredAt R
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def CenterStepAtEveryLevel : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀)
    (I : IdealSheaf k (T.Kf i)), IsStableOnCube V t B T i I → HasCenterStepBlowup D V t I

def LeafStepAtEveryLevel : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀)
    (I ψn ψd : IdealSheaf k (T.Kf i)) (Dn Dd : ℕ), IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd →
    1 ≤ Dn → 1 ≤ Dd → LeafStepAt D V t I ψn ψd Dn Dd

def EqualisationAtEveryLevel : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀),
    EqualisationAt D V t

def PreservedByLogStepAtEveryLevel : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀)
    (I : IdealSheaf k (T.Kf i)), IsStableOnCube V t B T i I → PreservedByLogStep D V t I

def StablePullbackToOpenOfModel : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀)
    (J : IdealSheaf k (T.Kf i)), IsStableOnCube V t B T i J → ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) →
    IsTorsorEquivariant D V t W → IsTorsorStableOn D V t W (pullback W (pullToTorsor D J))

def HasStableExtensionOnRadiusTorsor : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀),
    StablePrincipalization.ExistsStableIdealOfGoodOpen V D.X2.F (IsTorsorStableOn D V t) (IsTorsorEquivariant D V t) κ t

def OpenMovesPreserveCenterOnRadiusTorsor : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀),
    StablePrincipalization.OpenMovesPreserveCenter D.X2.F (torsorOpenMoves D V t) (IsTorsorEquivariant D V t)

def ExistsMonomialPowersOfLogRatio : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀)
    (ψn ψd : IdealSheaf k (T.Kf i)) (Dn Dd : ℕ), IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → 1 ≤ Dn → 1 ≤ Dd →
    ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → D.X2.F.G.IsCoveredByHomogeneousCharts W →
    (∀ R ∈ W, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) →
    (∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψn)) R ∧ IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψd)) R) →
    ∃ aa bb : IdealSheaf k D.K₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal D.X2.F W aa ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal D.X2.F W bb ∧
      ∀ (w : LocalSeminorm k (T.Kf i)) (w₂ : LocalSeminorm k D.K₂) (P : UntiltPoint V k D.K₂ t), w₂ ∈ D.X2.F.normSphere → w₂.RestrictsTo w → P.LiesOver w₂ →
        (∃ R ∈ W, w₂.IsCentredAt R) → ∀ y : ℝ,
          (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W aa P ≤ Real.exp ((Dn : ℝ) * Dd * y) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W bb P ↔ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ y)
end

end LogStepPreservation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
