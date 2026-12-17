import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConstancyConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def LiesOverStableBlowupAtLevel (i : ℕ) : Prop :=
  ∀ (Ψ : IdealSheaf Λ (T.Kf 0)) (mm : IdealSheaf Λ (T.Kf (i+1))) (Vt : PointSpace Λ (T.Kf (i+1))),
    IsStableOnCube V t B T 0 Ψ → (∀ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ), IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) mm R) →
    IsOpenSubspace Vt (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm) →
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt →
    ∀ R' ∈ Vt, (1 : T.Kf (i+1)) ∉ StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' →
      ∃ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, Dominates (R'.comap (baseEmbedding T (i+1))) R ∧
        StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' = spanIn R' (baseEmbedding T (i+1) '' StablePrincipalization.pulledBoundaryIdeal (T.X' 0) R)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def LiesOverStableBlowupAtAllLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, LiesOverStableBlowupAtLevel V t T i
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
