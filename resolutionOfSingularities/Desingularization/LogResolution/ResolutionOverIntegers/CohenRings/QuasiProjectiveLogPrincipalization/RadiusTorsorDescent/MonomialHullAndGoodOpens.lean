import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.OpenLocusConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace MonomialHull

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def LogBlowupPreservesMonomialHull : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ w₂ ∈ D.X2.F.tube Y ∩ D.X2.F.normSphere, restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.tube Vt →
    ∀ R ∈ normalizedBlowup D.X2.F.X (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s₁)), IsLogRegular (pullback D.X2.F.X D.X2.F.π) R → w₂.IsCentredAt R →
    ∀ RY ∈ Y, w₂.IsCentredAt RY →
      ∃ Tm : Finset D.K₂, (↑Tm : Set D.K₂) ⊆ boundaryMonoid (pullback D.X2.F.X D.X2.F.π) R ∧
        pullback D.X2.F.X sY R ⊆ spanIn R ↑Tm ∧ ∀ m ∈ Tm, m ∈ pullback D.X2.F.X sY RY

end
end MonomialHull
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace MonomialHull

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def RadiusTorsorOfChainDomainIsGoodInvariantOpen : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Vc2 : PointSpace k (T.Kf (i+2))),
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc2 → (∀ R ∈ (T.X' (i+2)).F.X, IsPrincipalAt (T.X' (i+2)).F.π R) →
  IsGoodOverBase D.X2.F.X D.X2.F.π (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) ∧
  (∃ W, D.X2.F.IsBlowupModel W ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) W) ∧
  D.X2.F.G.IsCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt)

end
end MonomialHull
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
