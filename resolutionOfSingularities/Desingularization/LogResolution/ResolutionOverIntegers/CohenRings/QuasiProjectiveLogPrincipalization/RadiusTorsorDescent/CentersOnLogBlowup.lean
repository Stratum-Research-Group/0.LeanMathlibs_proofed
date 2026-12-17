import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.MonomialHullAndGoodOpens
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace LogBlowupCenters

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def CenterOnLogBlowupLiesOverLogRegularCenter : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ w₂ ∈ D.X2.F.tube Y ∩ D.X2.F.normSphere, restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.tube Vt →
    ∀ R ∈ normalizedBlowup D.X2.F.X (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s₁)), IsLogRegular (pullback D.X2.F.X D.X2.F.π) R → w₂.IsCentredAt R →
    ∀ RY ∈ Y, w₂.IsCentredAt RY →
      ∃ (V₀ : PointSpace k D.K₂) (J₀ J₁ : IdealSheaf k D.K₂) (R₁ : Subalgebra k D.K₂),
        IsGoodOverBase D.X2.F.X D.X2.F.π V₀ ∧ (∃ W, D.X2.F.IsBlowupModel W ∧ IsOpenSubspace V₀ W) ∧ R ∈ V₀ ∧
        IsCoherentIdeal V₀ J₀ ∧ (∀ R' ∈ V₀, IsMonomialIdealAt (boundaryIdeal D) J₀ R') ∧ IsGoodOverBase D.X2.F.X D.X2.F.π (normalizedBlowup V₀ J₀) ∧
        IsCoherentIdeal (normalizedBlowup V₀ J₀) J₁ ∧ (∀ R' ∈ normalizedBlowup V₀ J₀, IsMonomialIdealAt (boundaryIdeal D) J₁ R') ∧
        R₁ ∈ normalizedBlowup V₀ J₀ ∧ R ≤ R₁ ∧ RY ∈ normalizedBlowup (normalizedBlowup V₀ J₀) J₁ ∧ R₁ ≤ RY ∧ Dominates RY R

end
end LogBlowupCenters
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
