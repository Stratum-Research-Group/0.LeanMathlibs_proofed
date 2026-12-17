import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def FiniteTrdeg : Prop := ∀ j, Algebra.trdeg Λ (T.Kf j) < Cardinal.aleph0

def cutLocus (i : ℕ) (tI m' s₁ : IdealSheaf Λ (T.Kf (i+1))) (Vt : PointSpace Λ (T.Kf (i+1))) : PointSpace Λ (T.Kf (i+1)) :=
  {R | R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI) m' ∧ IsPrincipalAt (pullback (T.X' (i+1)).F.X s₁) R ∧ ∃ R₀ ∈ Vt, Dominates R R₀}

def LogBlowupHomogeneousEquivariant (i : ℕ) : Prop :=
  ∀ s m s' : IdealSheaf Λ (T.Kf (i+1)), IsStableOnCube V t B T (i+1) s → IsStableOnCube V t B T (i+1) s' →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m → (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+1)).F) m R) →
    IsOpenSubspace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m) (normalizedBlowup (T.X' (i+1)).F.X s') →
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+1)).F) R) →
    (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F s) m)

def CutLocusOpenHomogeneous (i : ℕ) : Prop :=
  ∀ tI m' t' s₁ : IdealSheaf Λ (T.Kf (i+1)), ∀ Vt : PointSpace Λ (T.Kf (i+1)),
    IsStableOnCube V t B T (i+1) tI → IsStableOnCube V t B T (i+1) t' → IsStableOnCube V t B T (i+1) s₁ →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI) m' → (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI) m' →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+1)).F) m' R) →
    IsOpenSubspace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI) m') (normalizedBlowup (T.X' (i+1)).F.X t') →
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F tI) m', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+1)).F) R) →
    IsOpenSubspace Vt (normalizedBlowup (T.X' (i+1)).F.X s₁) → (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts Vt →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) Vt →
    IsOpenSubspace (cutLocus T i tI m' s₁ Vt) (normalizedBlowup (T.X' (i+1)).F.X t') ∧ (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts (cutLocus T i tI m' s₁ Vt) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) (cutLocus T i tI m' s₁ Vt)

def DominatesOfPrincipal (i : ℕ) : Prop :=
  ∀ (t' s₁ : IdealSheaf Λ (T.Kf (i+1))) (R R₀ : Subalgebra Λ (T.Kf (i+1))) (w : LocalSeminorm Λ (T.Kf (i+1))),
    IsStableOnCube V t B T (i+1) t' → IsStableOnCube V t B T (i+1) s₁ → R ∈ normalizedBlowup (T.X' (i+1)).F.X t' →
    IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+1)).F) R → IsPrincipalAt (pullback (T.X' (i+1)).F.X s₁) R →
    R₀ ∈ normalizedBlowup (T.X' (i+1)).F.X s₁ → w ∈ (T.X' (i+1)).F.normSphere → w.IsCentredAt R → w.IsCentredAt R₀ → Dominates R R₀

def JacobianNormContinuous (i : ℕ) : Prop :=
  ∀ (V' : PointSpace Λ (T.Kf (i+1))) (s' Jc : IdealSheaf Λ (T.Kf (i+1))), IsStableOnCube V t B T (i+1) s' →
    IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal (T.X' (i+1)).F V' Jc →
    ∀ w₀ ∈ (T.X' (i+1)).F.normSphere, w₀ ∈ (T.X' (i+1)).F.tube V' → ∀ c : ℝ, c < idealNorm V' Jc w₀ →
      ∃ U : Set (LocalSeminorm Λ (T.Kf (i+1))), @IsOpen _ (T.X' (i+1)).F.topology U ∧ w₀ ∈ U ∧
        ∀ w ∈ U, w ∈ (T.X' (i+1)).F.normSphere → w ∈ (T.X' (i+1)).F.tube V' → c < idealNorm V' Jc w

def LogBlowupConditionAt (κ : Type u) [Field κ] [CharP κ p] (i : ℕ) : Prop :=
  StablePrincipalization.ExistsStableLogBlowupPrincipalizing V (T.X' (i+1)).F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) (T.X' (i+1)) W W J) κ t

def JacobianConditionAt (i : ℕ) : Prop := StablePrincipalization.JacobianIsInvertibleMonomialIdeal V t (T.X' (i+1)).F
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def CubeTowerRegularityHypotheses : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      FiniteTrdeg T ∧ ∀ i, LogBlowupHomogeneousEquivariant V t T i ∧ CutLocusOpenHomogeneous V t T i ∧ DominatesOfPrincipal V t T i ∧ JacobianNormContinuous V t T i

def LogBlowupConditionAllLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, LogBlowupConditionAt V t T κ i

def JacobianConditionAllLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, JacobianConditionAt V t T i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
