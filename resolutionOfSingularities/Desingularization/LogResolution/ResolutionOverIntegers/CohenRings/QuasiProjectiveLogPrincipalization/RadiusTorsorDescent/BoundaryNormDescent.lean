import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RestrictionAndBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace MonomialNormDetermination

section
variable {k : Type u} [CommRing k]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k)

def IdealNormDeterminedByMonomialValues : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (W A W₂ : PointSpace k K') (J : IdealSheaf k K')
    (R : Subalgebra k K') (P Q : UntiltPoint V k K' tt), UntiltFieldIsValued V →
    (W = F.X ∨ F.IsBlowupModel W) → IsNormalVariety W → A ⊆ W → (∀ R' ∈ A, J R' ⊆ R') → F.IsBlowupModel W₂ → R ∈ W₂ →
    (IsCosupportedIn A J (pullback F.X F.π) ∨ (A = F.X ∧ J = F.π)) →
    (∃ R₀ ∈ A, Dominates R R₀) → (IsPrincipalAt (pullback A J) R ∨ R ∈ normalizedBlowup A J) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R → (∀ m ∈ boundaryMonoid (pullback F.X F.π) R, Q.seminorm m = P.seminorm m) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A J Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A J P

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def RadiusPowerNormEqBoundaryNorm : Prop :=
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (W : PointSpace k D.K₂) (eqv : PointSpace k D.K₂ → Prop),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) D.X2.F eqv W (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) r₀ →
    ∀ P ∈ boundaryPoints (Vp := V) (t := tt) D.X2.F W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) P ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P

def CenterAndBoundaryNormDescendOfChainDomain : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂)
    (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc → IsTorsorLogBlowupIdeal D Uc m →
    W ⊆ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m → StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 W →
    ∀ (P : UntiltPoint V k D.K₂ tt) (P₁ : UntiltPoint V k (T.Kf (i+1)) tt), P ∈ boundaryPoints D.X2.F W → OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) P P₁ →
      P₁ ∈ boundaryPoints (T.X' (i+1)).F U ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P

end
end MonomialNormDetermination
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
