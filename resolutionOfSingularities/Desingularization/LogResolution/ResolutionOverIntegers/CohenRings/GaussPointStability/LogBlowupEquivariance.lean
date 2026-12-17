import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableModelGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable (k : Type u) [CommRing k]

def LogRegularLocusEquivariant [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
  [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (sb : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
    TubeCoveredByUntiltPoints V t X'.F →
  ∀ s : IdealSheaf k K', IsStableAdmissibleIdeal V t (some N) X' s →
    X'.F.G.IsCoveredByHomogeneousCharts (blowupLogRegularLocus X'.F s) ∧ IsEquivariant V t (some N) X' (blowupLogRegularLocus X'.F s)

def LogBlowupEquivariant [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
  [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (sb : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
    TubeCoveredByUntiltPoints V t X'.F →
  ∀ (W U : PointSpace k K') (m : IdealSheaf k K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U →
    IsEquivariant V t (some N) X' U → IsCoherentIdeal U m → X'.F.G.IsHomogeneousIdeal U m →
    (∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) → (∀ R ∈ normalizedBlowup U m, IsLogRegular (pullback X'.F.X X'.F.π) R) →
    IsEquivariant V t (some N) X' (normalizedBlowup U m)

variable (p : ℕ) [Fact p.Prime] [IsLocalRing k] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {e mt : ℕ}
  (sb : Fin e → k) (t : Fin mt → k) (φ : k →+* k)

def EquivarianceForAllFaithfulBases : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V t B T → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation k p κ t V B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p t B →
    StableModelGluing.ExistsPrincipalizingStableModels V t B T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
