import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}

def ModelsSeeEachOther {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {tp : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} (s t : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i)
    (w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i) : Prop :=
  IsSeenMonomiallyAt (T.X' i).F s.1 t.1 w.1 ∧ IsSeenMonomiallyAt (T.X' i).F t.1 s.1 w.1

def ModelsGlueAcrossLogRatio (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (tp : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V tp B T i) (x y : ℝ) (s t : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i), x < y → ∃ r : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i, ∀ w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i,
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w ≤ y → IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 ∧ IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1) →
    (x ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w → IsSeenMonomiallyAt (T.X' i).F t.1 a.J w.1 ∧ IsSeenMonomiallyAt (T.X' i).F t.1 b.J w.1) →
    (x ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w ≤ y → ModelsSeeEachOther s t w) →
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w ≤ y → ModelsSeeEachOther r s w) ∧ (x ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm b w → ModelsSeeEachOther r t w)

def StableModelGluesAlongLevelIdeals (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (tp : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (α β : IdealSheaf k (T.Kf i)) (s t : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i α → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i β →
    ∃ r : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i, ∀ w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i,
      (idealNorm (T.X' i).F.X α w.1 ≤ Real.exp (-1) * idealNorm (T.X' i).F.X β w.1 →
        IsSeenMonomiallyAt (T.X' i).F s.1 α w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 β w.1 → ModelsSeeEachOther r s w) ∧
      (idealNorm (T.X' i).F.X β w.1 ≤ Real.exp (-1) * idealNorm (T.X' i).F.X α w.1 →
        IsSeenMonomiallyAt (T.X' i).F t.1 α w.1 → IsSeenMonomiallyAt (T.X' i).F t.1 β w.1 → ModelsSeeEachOther r t w) ∧
      (IsSeenMonomiallyAt (T.X' i).F s.1 α w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 β w.1 → IsSeenMonomiallyAt (T.X' i).F t.1 α w.1 →
        IsSeenMonomiallyAt (T.X' i).F t.1 β w.1 → ModelsSeeEachOther s t w → ModelsSeeEachOther r s w ∧ ModelsSeeEachOther r t w)

def IsCentredAtLogRegularPoint {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} (m : IdealSheaf k (T.Kf i))
    (w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i) (R : Subalgebra k (T.Kf i)) : Prop :=
  R ∈ blowupLogRegularLocus (T.X' i).F m ∧ w.1.IsCentredAt R

def IdealsSeeEachOther {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} (I J : IdealSheaf k (T.Kf i)) (w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i) : Prop :=
  IsSeenMonomiallyAt (T.X' i).F I J w.1 ∧ IsSeenMonomiallyAt (T.X' i).F J I w.1

def ExistsPrincipalizingStableModels (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (tp : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i n : ℕ) (J : Fin n → IdealSheaf k (T.Kf i)) (s t : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i), (∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i (J l)) →
    ∃ B₁ B₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeStableModel V tp B T i, ∀ w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i,
      (IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → (∀ l, IsSeenMonomiallyAt (T.X' i).F s.1 (J l) w.1) → ModelsSeeEachOther B₁ s w ∧
        ∃ R, IsCentredAtLogRegularPoint (V := V) B₁.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R) ∧
      (IsSeenMonomiallyAt (T.X' i).F t.1 unitIdeal w.1 → (∀ l, IsSeenMonomiallyAt (T.X' i).F t.1 (J l) w.1) → ModelsSeeEachOther B₂ t w ∧
        ∃ R, IsCentredAtLogRegularPoint (V := V) B₂.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R) ∧
      (IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → IsSeenMonomiallyAt (T.X' i).F t.1 unitIdeal w.1 → (∀ l, IsSeenMonomiallyAt (T.X' i).F s.1 (J l) w.1) →
        (∀ l, IsSeenMonomiallyAt (T.X' i).F t.1 (J l) w.1) → ModelsSeeEachOther s t w →
        ∃ R, IsCentredAtLogRegularPoint (V := V) B₁.1 w R ∧ IsCentredAtLogRegularPoint (V := V) B₂.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R)

def WeightedSumModelLocallyEquivalent (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (tp : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (B₁ B₂ α β : IdealSheaf k (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i B₁ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i B₂ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i α →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tp B T i β → ∃ M : ℕ, ∀ w : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere T i,
      (∀ R, IsCentredAtLogRegularPoint (V := V) B₁ w R → IsPrincipalAt (pullback (T.X' i).F.X α) R → IsPrincipalAt (pullback (T.X' i).F.X β) R →
        IsPrincipalAt (pullback (T.X' i).F.X (idealAdd α (idealMul β (T.X' i).F.π))) R →
        IsSeenMonomiallyAt (T.X' i).F B₁ α w.1 → IsSeenMonomiallyAt (T.X' i).F B₁ β w.1 →
        idealNorm (T.X' i).F.X α w.1 ≤ Real.exp (-1) * idealNorm (T.X' i).F.X β w.1 →
        IdealsSeeEachOther (idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M))) B₁ w) ∧
      (∀ R, IsCentredAtLogRegularPoint (V := V) B₂ w R → IsPrincipalAt (pullback (T.X' i).F.X α) R → IsPrincipalAt (pullback (T.X' i).F.X β) R →
        IsPrincipalAt (pullback (T.X' i).F.X (idealAdd (idealMul α (T.X' i).F.π) β)) R →
        IsSeenMonomiallyAt (T.X' i).F B₂ α w.1 → IsSeenMonomiallyAt (T.X' i).F B₂ β w.1 →
        idealNorm (T.X' i).F.X β w.1 ≤ Real.exp (-1) * idealNorm (T.X' i).F.X α w.1 →
        IdealsSeeEachOther (idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M))) B₂ w) ∧
      (∀ R, IsCentredAtLogRegularPoint (V := V) B₁ w R → IsCentredAtLogRegularPoint (V := V) B₂ w R → IsPrincipalAt (pullback (T.X' i).F.X α) R →
        IsPrincipalAt (pullback (T.X' i).F.X β) R → IsSeenMonomiallyAt (T.X' i).F B₁ α w.1 → IsSeenMonomiallyAt (T.X' i).F B₁ β w.1 →
        IsSeenMonomiallyAt (T.X' i).F B₂ α w.1 → IsSeenMonomiallyAt (T.X' i).F B₂ β w.1 → IdealsSeeEachOther B₁ B₂ w →
        IdealsSeeEachOther (idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M))) B₁ w ∧
        IdealsSeeEachOther (idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M))) B₂ w)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
