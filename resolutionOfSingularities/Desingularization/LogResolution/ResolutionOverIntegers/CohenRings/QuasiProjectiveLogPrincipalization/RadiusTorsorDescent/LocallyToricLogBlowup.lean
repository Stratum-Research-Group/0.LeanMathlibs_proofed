import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBallOfLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def LogBlowupOfCubeIsLocallyToric : Prop :=
  ∀ (U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc →
    ∀ z ∈ U, ∀ R' ∈ Uc, ∀ W' : Subalgebra k (T.Kf (i+2)), (∀ x, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R' →
      Dominates (W'.comap (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2)))) z →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (z.map (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))))
        ((IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))) '' boundaryMonoid (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) z ∪ {T.μ (i+1)})
        (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) R'

def LogBlowupOfTorsorIsLocallyToric : Prop :=
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc → IsTorsorLogBlowupIdeal D Uc m →
    IsOpenSubspace W (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) → StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 W →
    ∀ z ∈ Uc, ∀ R' ∈ W, ∀ W' : Subalgebra k D.K₂, (∀ x, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R' →
      Dominates (W'.comap (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂)) z →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (z.map (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂))
        ((IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂) '' boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) z ∪ {D.Tt}) (boundaryIdeal D) R'

def LogBlowupOfTorsorLiesOverTorsor : Prop :=
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc → IsTorsorLogBlowupIdeal D Uc m →
    IsOpenSubspace W (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) →
    (∀ R₂ ∈ D.X2.F.X, (1 : D.K₂) ∈ D.X2.F.π R₂ →
      comapBase (K := T.Kf (i+2)) R₂ ∈ (T.X' (i+2)).F.X ∧ (1 : T.Kf (i+2)) ∈ (T.X' (i+2)).F.π (comapBase R₂)) ∧
    ∀ RW ∈ W, ∀ R ∈ (T.X' (i+2)).F.X, Dominates (comapBase (K := T.Kf (i+2)) RW) R →
      ∃ R₂ ∈ D.X2.F.X, Dominates RW R₂ ∧
        ∀ f ∈ (T.X' (i+2)).F.π R, algebraMap (T.Kf (i+2)) D.K₂ f ∈ D.X2.F.π R₂

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups
