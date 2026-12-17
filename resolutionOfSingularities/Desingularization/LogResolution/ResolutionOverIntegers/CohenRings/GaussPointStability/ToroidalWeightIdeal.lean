import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorMonomialDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WeightIdealMonomiality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ)

def IntegralClosureMonomialIdealIsMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) → ∀ M ⊆ boundaryMonoid (pullback X π₀) R,
    idealIntegralClosure R (spanIn R M) = spanIn R (idealIntegralClosure R (spanIn R M) ∩ boundaryMonoid (pullback X π₀) R)

def IntegralClosureMonomialOfTorsorNormRelation : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ (J' : IdealSheaf Λ K') (Jbar : IdealSheaf Λ K) (d : ℕ),
  F'.IsAdmissibleIdeal (normalizedBlowup F'.X mp) J' → (∀ R' ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) J' R') → F.IsAdmissibleIdeal Vt Jbar →
  (∀ w' ∈ F'.tube F'.X, ∀ w, w'.RestrictsTo w →
    idealNorm Vt Jbar w = (idealNorm F'.X mp w' ^ d * idealNorm (normalizedBlowup F'.X mp) J' w') ^ r) →
  ∀ R ∈ Vt, IsMonomialIdealAt (pullback F.X F.π) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal Jbar) R

def PushforwardProductIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (J J' : IdealSheaf Λ K) (d p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) →
  (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) → IsGoodOverBase X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  IsCoherentIdeal (normalizedBlowup V J) J' → (∀ R ∈ normalizedBlowup V J, IsMonomialIdealAt (pullback X π₀) J' R) →
  ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) →
    IsMonomialIdealAt (pullback X π₀) (extendByClosure (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d) J')) R

def TorsorMonomialFactorization : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ R' ∈ F'.X, ∀ g ∈ boundaryMonoid (pullback F'.X F'.π) R',
    ∃ e, IsUnitIn R' e ∧ ∃ (f : K) (b : ℤ), g = e * algebraMap K K' f * T ^ b

def ExistsMonomialHull : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W V : PointSpace Λ K) (Jbar : IdealSheaf Λ K),
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsLogRegularPrincipal (pullback F.X F.π) R) → IsCoherentIdeal V Jbar → IsCosupportedIn V Jbar (pullback F.X F.π) →
  ∃ m, IsCoherentIdeal V m ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R ∧ Jbar R ⊆ m R) ∧
    ∀ w ∈ F.normSphere ∩ F.tube V, ∃ u ∈ F.normSphere ∩ F.tube V,
      (∀ R ∈ V, w.IsCentredAt R → ∃ R' ∈ V, u.IsCentredAt R' ∧ R ≤ R') ∧
      (∀ R ∈ V, w.IsCentredAt R → ∀ x ∈ boundaryMonoid (pullback F.X F.π) R, u.v x = w.v x) ∧
      idealNorm V Jbar u = idealNorm V m w

def ExistsChartWithMonomialHullGenerators : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W V : PointSpace Λ K) (Jbar : IdealSheaf Λ K),
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsLogRegularPrincipal (pullback F.X F.π) R) → IsCoherentIdeal V Jbar → IsCosupportedIn V Jbar (pullback F.X F.π) →
  ∀ R ∈ V, ∃ (A : Subalgebra Λ K) (T : Set K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ T.Finite ∧ T ⊆ A ∧
    ∀ R'' ∈ spec A, T ⊆ boundaryMonoid (pullback F.X F.π) R'' ∧ Jbar R'' ⊆ spanIn R'' T ∧
      ∀ M ⊆ boundaryMonoid (pullback F.X F.π) R'', Jbar R'' ⊆ spanIn R'' M → T ⊆ spanIn R'' M
end

def ToroidalCaseOfWeightIdealHypotheses (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  WeightIdealMonomialOnTorsorBlowup Λ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.WeightIdealCoherentHomogeneous Λ → ForallFrobeniusLiftBase Λ (fun _ t => IntegralClosureMonomialOfTorsorNormRelation Λ t) → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient Λ → TorsorBlowupDescendsToLogBlowup Λ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
