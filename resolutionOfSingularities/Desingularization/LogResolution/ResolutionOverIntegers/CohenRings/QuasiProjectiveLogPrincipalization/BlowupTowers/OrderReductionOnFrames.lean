import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def StandardUntiltHypotheses {K : Type u} [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ ∧ F.p = p ∧ BoundaryContainsParameters F t ∧ BoundedSeminormsArePullbacks Vp κ ∧ UntiltFieldIsValued Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp ∧ TubeCoveredByUntiltPoints Vp t F

def OrderReductionOnRadiusTorsorFrames : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) ,
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp → StablePrincipalization.GrowthTransfersToRadiusTorsor (t := t) Vp F F₂ (fun _ => True)

def OrderReductionOnTorusFrames : Prop :=
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (j : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) ,
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp → StablePrincipalization.OrderAtEndOfTower (t := t) Vp F₂ (fun _ _ => False) (fun _ => True) κ

def StablePullbackOnTorusFrames : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) ,
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → StablePullbackOnBlowupOpen (Vp := Vp) (t := t) F (fun _ _ => False)
      (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) (fun _ => True)

def BoundaryNormEqOfUntiltRestrictsTo : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (P : UntiltPoint Vp Λ K t) (P' : UntiltPoint Vp Λ K₂ t),
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ →
    UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P → P ∈ boundaryPoints F F.X → P' ∈ boundaryPoints F₂ F₂.X →
    untiltIdealNorm F₂.X F₂.π P' = untiltIdealNorm F.X F.π P

end

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (PullToExtensionInvertibleOfTorsor)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
