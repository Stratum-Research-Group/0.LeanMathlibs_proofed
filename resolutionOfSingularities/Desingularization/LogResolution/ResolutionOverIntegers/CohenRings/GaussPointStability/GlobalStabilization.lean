import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

variable (Λ : Type u) [CommRing Λ]

def GlobalStabilisation [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u)
  [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
    TubeCoveredByUntiltPoints V t X'.F →
  ∀ J : IdealSheaf Λ K', X'.F.IsAdmissibleIdeal X'.F.X J → ∃ (Jst : IdealSheaf Λ K') (D : ℕ), 0 < D ∧ IsStableAdmissibleIdeal V t (some N) X' Jst ∧
    (∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, idealNorm X'.F.X Jst w = supIdealNormOverClosedMoves V t N X' J w ^ D) ∧
    ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, (∀ P Q : UntiltPoint V Λ K' t, P.LiesOver w → IsMove (some N) X' P Q true →
      untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) → supIdealNormOverClosedMoves V t N X' J w = idealNorm X'.F.X J w

def EquivariantOpenExtendsToStable [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u)
  [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
    TubeCoveredByUntiltPoints V t X'.F →
  ∀ (I : IdealSheaf Λ K') (U : PointSpace Λ K'), X'.F.IsAdmissibleIdeal X'.F.X I → IsOpenSubspace U (normalizedBlowup X'.F.X I) → U.Nonempty →
    X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t (some N) X' U →
    ∃ I', IsStableAdmissibleIdeal V t (some N) X' I' ∧ IsOpenSubspace U (normalizedBlowup X'.F.X I')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
