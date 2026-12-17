import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentDomains
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace RadiusTorsorTower
export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower (TowerLevel IsRegularLogBlowupStep)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ)

structure RadiusTorsorFrame (r₀ : ℕ) where
  K₂ : Type u
  [instField : Field K₂]
  [instAlgebraBaseRing : Algebra k K₂]
  [instAlgebraFunctionField : Algebra K K₂]
  [instAlgebraCubeField : Algebra (T.Kf i) K₂]
  [towB : IsScalarTower k K K₂]
  [towc : IsScalarTower k (T.Kf i) K₂]
  [towBc : IsScalarTower K (T.Kf i) K₂]
  X2 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F (i+1) K₂
  Tt : K₂
  rad : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsRadiusTorsorVariable (T.X' i).F X2.F Tt r₀
  v_last : X2.v (Fin.last i) = Tt
  v_cast : ∀ l : Fin i, X2.v l.castSucc = algebraMap (T.Kf i) K₂ ((T.X' i).v l)

attribute [instance] RadiusTorsorFrame.instField RadiusTorsorFrame.instAlgebraBaseRing RadiusTorsorFrame.instAlgebraFunctionField RadiusTorsorFrame.instAlgebraCubeField RadiusTorsorFrame.towB RadiusTorsorFrame.towc RadiusTorsorFrame.towBc

variable {T i} {r₀ : ℕ} (D : RadiusTorsorFrame T i r₀) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k)

def torsorOpenMoves : UntiltPointRel V k D.K₂ t := StablePrincipalization.openMove V t (some B.N) D.X2

def IsTorsorEquivariant : PointSpace k D.K₂ → Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) D.X2

def IsTorsorStableOn : PointSpace k D.K₂ → IdealSheaf k D.K₂ → Prop := fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) D.X2 W W J

def pullToTorsor (J : IdealSheaf k (T.Kf i)) : IdealSheaf k D.K₂ := pullToExtension (T.X' i).F.X J

def radiusVarIdeal : IdealSheaf k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt

def IsTowerLevel (I : IdealSheaf k (T.Kf i)) (Vb W : PointSpace k D.K₂) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W Vb ∧ WindowHypotheses (p := p) D.X2.F (IsTorsorEquivariant D V t) W (pullback Vb (radiusVarIdeal D)) r₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsUnitRadiusQuotient (T.X' i).F D.Tt r₀ W ∧
    IsTorsorStableOn D V t W (pullback Vb (pullToTorsor D I))

def IsTowerStepWithLogBlowup (I₀ : IdealSheaf k (T.Kf i)) (keep : Bool) (Vb W W'' : PointSpace k D.K₂) : Prop :=
  ∃ (I J mm : IdealSheaf k D.K₂) (Dx : ℕ) (W' : PointSpace k D.K₂),
    StablePrincipalization.IsTowerLevel D.X2.F (torsorOpenMoves D V t) W W' (pullback Vb (radiusVarIdeal D)) (pullback Vb (pullToTorsor D I₀)) I J Dx ∧
    IsCoherentIdeal W' mm ∧ D.X2.F.G.IsHomogeneousIdeal W' mm ∧ (∀ R ∈ W', IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) mm R) ∧ W'' = normalizedBlowup W' mm ∧
    (∀ R ∈ W'', IsPrincipalAt (pullback W J) R) ∧
    (keep = true → W' = normalizedBlowup W I ∧
      ∀ P ∈ boundaryPoints (Vp := V) (t := t) D.X2.F W, IsConstOnUnitBall D.X2.F W W J P → IsConstOnUnitBall D.X2.F W W I P)

variable {n : ℕ}

def IsTowerStep (I₀ : IdealSheaf k (T.Kf i)) (d₀ d d' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n) : Prop :=
  IsTowerStepWithLogBlowup D V t I₀ true d₀.W0 d.W0 d'.W0 ∧ ∀ l, IsTowerStepWithLogBlowup D V t I₀ false (d₀.W l) (d.W l) (d'.W l)

def TorsorLiftConditions (I : IdealSheaf k (T.Kf i)) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))) (M : ℕ)
    (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) : Prop :=
  0 < r₀ ∧ (∀ w, (w ∈ U₀ ∨ ∃ l, w ∈ U l) → lift w ∈ D.X2.F.normSphere ∧ (lift w).RestrictsTo w) ∧
  ∀ Wm W : PointSpace k D.K₂, D.X2.F.IsBlowupModel Wm → IsOpenSubspace W Wm →
    ∀ P ∈ boundaryPoints (Vp := V) (t := t) D.X2.F W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (pullToTorsor D I) P

def TowerInvariant (I ψn ψd : IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i)))
    (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) (x : ℝ) (d₀ d : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n) : Prop :=
  IsTowerLevel D V t I d₀.W0 d.W0 ∧
  (∀ l, IsTowerLevel D V t I (d₀.W l) (d.W l) ∧ ∀ R ∈ d.W l,
    IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψn)) R ∧ IsPrincipalAt (pullback D.X2.F.X (pullToTorsor D ψd)) R) ∧
  (∀ l, IsOpenSubspace (d.Oc l) d.W0 ∧ IsOpenSubspace (d.Oc l) (d.W l) ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (d.Oc l)) ∧
  (∀ w ∈ U₀, ∃ R ∈ d.W0, (lift w).IsCentredAt R) ∧
  ∀ l, (∀ w ∈ U l, ∃ R ∈ d.W l, (lift w).IsCentredAt R) ∧
    ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x → ∃ R ∈ d.Oc l, (lift w).IsCentredAt R

def IsCenterTowerStart (s₀ m₀ : IdealSheaf k (T.Kf i)) (mt : IdealSheaf k D.K₂) (W0 : PointSpace k D.K₂) : Prop :=
  IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' i).F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt ∧
  D.X2.F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' i).F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt ∧
  (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' i).F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) mt R) ∧
  (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' i).F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) ∧
  W0 = normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' i).F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def TowerStartExists : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i))
    (s : Fin n → IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i)))
    (m₀ e₀ : IdealSheaf k (T.Kf i)) (e : Fin n → IdealSheaf k (T.Kf i)) (Vl Ol : Fin n → PointSpace k (T.Kf i)),
    IsStableOnCube V t B T i s₀ → IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → (∀ l, IsStableOnCube V t B T i (s l)) →
    1 ≤ Dn → 1 ≤ Dd → U₀ ⊆ (T.X' i).F.normSphere → (∀ l, U l ⊆ (T.X' i).F.normSphere) →
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a →
      w ∈ U₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) s₀ w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ (s l) w) →
    DescentDomains.IsLeafDomainData V t B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol →
    ∃ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (M : ℕ) (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) (mt : IdealSheaf k D.K₂)
      (d₀ : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n),
      TorsorLiftConditions D V t I U₀ U M lift ∧ IsCenterTowerStart D s₀ m₀ mt d₀.W0 ∧ TowerInvariant D V t I ψn ψd Dn Dd U₀ U lift a d₀ d₀

def TowerStepExists : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i n : ℕ) (I ψn ψd : IdealSheaf k (T.Kf i))
    (Dn Dd : ℕ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))) (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (M : ℕ)
    (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) (d₀ d : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n) (x x' : ℝ),
    IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → 1 ≤ Dn → 1 ≤ Dd →
    TorsorLiftConditions D V t I U₀ U M lift → x' < x → TowerInvariant D V t I ψn ψd Dn Dd U₀ U lift x d₀ d →
    ∃ d' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n, IsTowerStep D V t I d₀ d d' ∧ TowerInvariant D V t I ψn ψd Dn Dd U₀ U lift x' d₀ d'

def PrincipalizationOfLongTower : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i))
    (s : Fin n → IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a' a : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i)))
    (m₀ e₀ : IdealSheaf k (T.Kf i)) (e : Fin n → IdealSheaf k (T.Kf i)) (Vl Ol : Fin n → PointSpace k (T.Kf i))
    (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (M : ℕ) (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) (mt : IdealSheaf k D.K₂) (L : ℕ)
    (d : ℕ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.TowerLevel (k := k) D.K₂ n) (x : ℕ → ℝ),
    IsStableOnCube V t B T i s₀ → IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → (∀ l, IsStableOnCube V t B T i (s l)) →
    1 ≤ Dn → 1 ≤ Dd → a' < a → U₀ ⊆ (T.X' i).F.normSphere → (∀ l, U l ⊆ (T.X' i).F.normSphere) →
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a →
      w ∈ U₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) s₀ w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ (s l) w) →
    DescentDomains.IsLeafDomainData V t B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol →
    TorsorLiftConditions D V t I U₀ U M lift → IsCenterTowerStart D s₀ m₀ mt (d 0).W0 → r₀ * M + 1 ≤ L → x 0 = a → x L = a' →
    (∀ j < L, x (j + 1) < x j) → (∀ j ≤ L, TowerInvariant D V t I ψn ψd Dn Dd U₀ U lift (x j) (d 0) (d j)) →
    (∀ j < L, IsTowerStep D V t I (d 0) (d j) (d (j + 1))) →
    DescentDomains.ExistsDescentDomainsInLogBlowup V t B T i n s₀ I ψn ψd Dn Dd a' U₀ U m₀
end

end RadiusTorsorTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
