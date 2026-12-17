import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def CubeChartPointIsLocallyToric : Prop :=
  ∀ (U : PointSpace k (T.Kf (i+1))), StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U →
    ∀ z ∈ U, ∀ R₁ ∈ cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1)), ∀ W' : Subalgebra k (T.Kf (i+2)),
      (∀ x, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R₁ →
      Dominates (W'.comap (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2)))) z →
      IsChartPoint R₁ ∧ IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) R₁ ∧ (∃ R ∈ (T.X' (i+2)).F.X, Dominates R₁ R) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (z.map (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))))
        ((IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))) '' boundaryMonoid (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) z ∪ {T.μ (i+1)})
        (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) R₁

def TorsorChartPointIsLocallyToric : Prop :=
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))), StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    ∀ z ∈ Uc, ∀ R₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt, ∀ W' : Subalgebra k D.K₂, (∀ x, x ∈ W' ∨ x⁻¹ ∈ W') →
      Dominates W' R₁ → Dominates (W'.comap (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂)) z →
      IsChartPoint R₁ ∧ IsLogRegular (boundaryIdeal D) R₁ ∧ (∃ R ∈ D.X2.F.X, Dominates R₁ R) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (z.map (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂))
        ((IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂) '' boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) z ∪ {D.Tt}) (boundaryIdeal D) R₁

def RadiusTorsorPointDominatesTorsorPoint : Prop :=
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))), StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    ∀ R₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt, ∃ R₂ ∈ D.X2.F.X, Dominates R₁ R₂

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints
