import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def levelUnitLocus {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ) (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i)
    (W0 : PointSpace k (T.Kf (i+1))) : PointSpace k (T.Kf (i+1)) :=
  {R' | R' ∈ W0 ∧ ∃ a' b' : T.Kf (i+1), pullToExtension (T.X' i).F.X (idealPow a.J b.D) R' = spanIn R' {a'} ∧
    pullToExtension (T.X' i).F.X (idealPow b.J a.D) R' = spanIn R' {b'} ∧ IsUnitIn R' (T.μ i ^ (a.D * b.D) * b' / a')}

def descent {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ) (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i)
    (W0 : PointSpace k (T.Kf (i+1))) : PointSpace k (T.Kf i) :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := T.Kf i) (normalizedBlowup (levelUnitLocus T i a b W0) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct (T.X' (i+1)).F.G (a.D * b.D)))

def HasLevelDataAt {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i)
    (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)) (R : Subalgebra k (T.Kf (i+1))) : Prop :=
  T.μ i ∈ R ∧ ∃ a' b' g : T.Kf (i+1), a' ∈ R ∧ b' ∈ R ∧
    pullToExtension (T.X' i).F.X (idealPow a.J b.D) R = spanIn R {a'} ∧ pullToExtension (T.X' i).F.X (idealPow b.J a.D) R = spanIn R {b'} ∧
    spanIn R {a', T.μ i ^ (a.D * b.D) * b'} = spanIn R {g} ∧
    u.1.v a' = idealNorm (T.X' i).F.X a.J w.1 ^ b.D ∧ u.1.v b' = idealNorm (T.X' i).F.X b.J w.1 ^ a.D

def LiesOnWall {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i)
    (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)) : Prop :=
  restrictToSubfield (K := T.Kf i) u.1 = w.1 ∧ -1 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w < 0 ∧
    Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w

def IsRegularEquivariantCubeOpen (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)
    (W0 : PointSpace k (T.Kf (i+1))) : Prop :=
  ∃ Wp, (T.X' (i+1)).F.IsBlowupModel Wp ∧ IsOpenSubspace W0 Wp ∧ (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts W0 ∧
    (∀ R ∈ W0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) W0

def DescentIsOpenInBlowup (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i) (W0 : PointSpace k (T.Kf (i+1))), IsRegularEquivariantCubeOpen V t T i W0 →
    ∃ I : IdealSheaf k (T.Kf i), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I ∧ IsOpenSubspace (descent T i a b W0) (normalizedBlowup (T.X' i).F.X I) ∧
      (T.X' i).F.G.IsCoveredByHomogeneousCharts (descent T i a b W0) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) (descent T i a b W0)

def ExistsMonomialGeneratorOfPrincipalOnCube (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b J : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i) (W0 : PointSpace k (T.Kf (i+1))), IsRegularEquivariantCubeOpen V t T i W0 →
    ∀ (u : CubeNormSphere T (i+1)) (R : Subalgebra k (T.Kf (i+1))), R ∈ levelUnitLocus T i a b W0 → u.1.IsCentredAt R →
      IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R →
      ∃ R₀ ∈ descent T i a b W0, (restrictToSubfield (K := T.Kf i) u.1).IsCentredAt R₀ ∧
        ∃ g ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R₀, pullback (T.X' i).F.X J.J R₀ = spanIn R₀ {g}

def SliceCubeGeometry (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b J : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V t B T i) (Ξ : CubeStableModel V t B T (i+1)) (s₁ s₂ : CubeStableModel V t B T i),
  ∃ (W0 : PointSpace k (T.Kf (i+1))) (A : CubeStableModel V t B T i → PointSpace k (T.Kf (i+1))), IsRegularEquivariantCubeOpen V t T i W0 ∧
    (∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
      IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
      IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 →
      ∃ R ∈ W0, u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R) ∧
    (∀ s : CubeStableModel V t B T i, (s = s₁ ∨ s = s₂) → ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
      IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
      IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 →
      IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X s.1) u.1 → IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Ξ.1 u.1 →
      ∃ R ∈ W0 ∩ A s, u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R) ∧
    (∀ s : CubeStableModel V t B T i, (s = s₁ ∨ s = s₂) → ∀ (I : IdealSheaf k (T.Kf i)), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I →
      IsOpenSubspace (descent T i a b W0) (normalizedBlowup (T.X' i).F.X I) →
      ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)) (R : Subalgebra k (T.Kf (i+1))),
      restrictToSubfield (K := T.Kf i) u.1 = w.1 → R ∈ levelUnitLocus T i a b W0 ∩ A s → u.1.IsCentredAt R →
      IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      (∃ R₀ ∈ descent T i a b W0, w.1.IsCentredAt R₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt (T.X' i).F s.1 R₀ w.1) ∧
        IsSeenMonomiallyAt (T.X' i).F s.1 I w.1)
end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def SliceDescentOpenForAllFaithfulBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice.SliceDescentOpen V t B T

def SliceCubeGeometryForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B →
      SliceCubeGeometry V t B T ∧ DescentIsOpenInBlowup V t B T ∧ ExistsMonomialGeneratorOfPrincipalOnCube V t B T

def TowerStepIsCubeFrame : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ), Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
