import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SliceMonomialBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def SliceExistsStableIdeal (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b J : StableRationalIdeal V t B T i) (Ξ : CubeStableModel V t B T (i+1)) (s₁ s₂ : CubeStableModel V t B T i),
  ∃ r : CubeStableModel V t B T i, ∀ w : CubeNormSphere T i, -1 < logNorm a w - logNorm b w → logNorm a w - logNorm b w < 0 →
    (∀ u : CubeNormSphere T (i+1), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 →
      Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = logNorm a w - logNorm b w →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F r.1 J.J w.1 ∧
    ∀ s : CubeStableModel V t B T i, (s = s₁ ∨ s = s₂) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      (∀ u : CubeNormSphere T (i+1), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 →
        Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = logNorm a w - logNorm b w →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X s.1) u.1 ∧
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Ξ.1 u.1) →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F r.1 s.1 w.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 r.1 w.1

def SliceDescentOpen (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b J : StableRationalIdeal V t B T i) (Ξ : CubeStableModel V t B T (i+1)) (s₁ s₂ : CubeStableModel V t B T i),
  ∃ (I : IdealSheaf k (T.Kf i)) (U : PointSpace k (T.Kf i)), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I ∧
    IsOpenSubspace U (normalizedBlowup (T.X' i).F.X I) ∧ (T.X' i).F.G.IsCoveredByHomogeneousCharts U ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) U ∧
    ∀ w : CubeNormSphere T i, -1 < logNorm a w - logNorm b w → logNorm a w - logNorm b w < 0 →
    (∀ u : CubeNormSphere T (i+1), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 →
      Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = logNorm a w - logNorm b w →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1) →
    (∃ R ∈ U, w.1.IsCentredAt R ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt (T.X' i).F J.J R w.1) ∧
    ∀ s : CubeStableModel V t B T i, (s = s₁ ∨ s = s₂) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      (∀ u : CubeNormSphere T (i+1), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 →
        Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = logNorm a w - logNorm b w →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X s.1) u.1 ∧
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Ξ.1 u.1) →
      (∃ R ∈ U, w.1.IsCentredAt R ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt (T.X' i).F s.1 R w.1) ∧
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 I w.1

def ExtendsToStableIdeal (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (I : IdealSheaf k (T.Kf i)) (U : PointSpace k (T.Kf i)), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I →
    IsOpenSubspace U (normalizedBlowup (T.X' i).F.X I) → U.Nonempty → (T.X' i).F.G.IsCoveredByHomogeneousCharts U →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) U →
    ∃ r : CubeStableModel V t B T i, IsOpenSubspace U (normalizedBlowup (T.X' i).F.X r.1) ∧
      ∀ (s : CubeStableModel V t B T i) (w : CubeNormSphere T i), (∃ R ∈ U, w.1.IsCentredAt R) →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 I w.1 →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 r.1 w.1
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
