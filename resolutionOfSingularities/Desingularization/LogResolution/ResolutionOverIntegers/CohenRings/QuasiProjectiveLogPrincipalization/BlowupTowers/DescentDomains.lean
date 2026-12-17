import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CubeTowerDominatingIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealLevels
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace DescentDomains

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def ExistsDescentDomains (V : PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i))
    (Dn Dd : ℕ) (a' : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))) :
    Prop :=
  ∃ (t₀ : IdealSheaf k (T.Kf i)) (tl : Fin n → IdealSheaf k (T.Kf i)) (D₀ : PointSpace k (T.Kf i)) (D : Fin n → PointSpace k (T.Kf i)),
    IsStableOnCube V t B T i t₀ ∧ (∀ l, IsStableOnCube V t B T i (tl l)) ∧
    D₀ ⊆ normalizedBlowup (T.X' i).F.X t₀ ∧ (∀ l, D l ⊆ normalizedBlowup (T.X' i).F.X (tl l)) ∧
    (∀ R ∈ D₀, IsLogRegular (pullback (T.X' i).F.X (T.X' i).F.π) R ∧ IsPrincipalAt (pullback (T.X' i).F.X I) R ∧
      IsPrincipalAt (pullback (T.X' i).F.X s₀) R) ∧
    (∀ l, ∀ R ∈ D l, IsLogRegular (pullback (T.X' i).F.X (T.X' i).F.π) R ∧ IsPrincipalAt (pullback (T.X' i).F.X I) R) ∧
    (∀ w ∈ U₀, ∃ R ∈ D₀, w.IsCentredAt R) ∧
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ I w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ t₀ w) ∧
    ∀ l, (∀ w ∈ U l, ∃ R ∈ D l, w.IsCentredAt R) ∧
      ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a' → ∃ R ∈ D l, R ∈ D₀ ∧ w.IsCentredAt R

def ExistsDescentDomainsOfHypotheses (V : PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) : Prop :=
  ∀ (n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i)) (s : Fin n → IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a' a : ℝ)
    (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))),
    IsStableOnCube V t B T i s₀ → IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → (∀ l, IsStableOnCube V t B T i (s l)) →
    1 ≤ Dn → 1 ≤ Dd → a' < a → U₀ ⊆ (T.X' i).F.normSphere → (∀ l, U l ⊆ (T.X' i).F.normSphere) →
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a →
      w ∈ U₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) s₀ w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ (s l) w) →
    ExistsDescentDomains V t B T i n s₀ I ψn ψd Dn Dd a' U₀ U
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def ExistsDescentDomainsOnCubeTower : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ i, ExistsDescentDomainsOfHypotheses V t B T i
end

end DescentDomains
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (logRatioNorm)
universe u

namespace DescentDomains

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def IsLeafDomainData (V : PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i n : ℕ) (s₀ ψn ψd : IdealSheaf k (T.Kf i))
    (Dn Dd : ℕ) (a : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))) (m₀ e₀ : IdealSheaf k (T.Kf i))
    (e : Fin n → IdealSheaf k (T.Kf i)) (Vl Ol : Fin n → PointSpace k (T.Kf i)) : Prop :=
  IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀ ∧ (T.X' i).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀ ∧
  (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m₀ R) ∧
  IsStableOnCube V t B T i e₀ ∧ IsOpenSubspace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) (normalizedBlowup (T.X' i).F.X e₀) ∧
  (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R) ∧
  (T.X' i).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) ∧
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) ∧
  (∀ w ∈ U₀, ∃ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀, w.IsCentredAt R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψn) R ∧
    IsPrincipalAt (pullback (T.X' i).F.X ψd) R) ∧
  ∀ l, IsStableOnCube V t B T i (e l) ∧ IsOpenSubspace (Vl l) (normalizedBlowup (T.X' i).F.X (e l)) ∧
    (∀ R ∈ Vl l, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψn) R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψd) R) ∧
    (T.X' i).F.G.IsCoveredByHomogeneousCharts (Vl l) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) (Vl l) ∧
    (∀ w ∈ U l, ∃ R ∈ Vl l, w.IsCentredAt R) ∧
    IsOpenSubspace (Ol l) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) ∧ IsOpenSubspace (Ol l) (Vl l) ∧ (T.X' i).F.G.IsCoveredByHomogeneousCharts (Ol l) ∧
    ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a → ∃ R ∈ Ol l, w.IsCentredAt R

def ExistsDescentDomainsInLogBlowup (V : PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i))
    (Dn Dd : ℕ) (a' : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))) (m₀ : IdealSheaf k (T.Kf i)) : Prop :=
  ∃ (t₀ : IdealSheaf k (T.Kf i)) (tl : Fin n → IdealSheaf k (T.Kf i)) (D₀ : PointSpace k (T.Kf i)) (D : Fin n → PointSpace k (T.Kf i)),
    IsStableOnCube V t B T i t₀ ∧ (∀ l, IsStableOnCube V t B T i (tl l)) ∧
    D₀ ⊆ normalizedBlowup (T.X' i).F.X t₀ ∧ (∀ l, D l ⊆ normalizedBlowup (T.X' i).F.X (tl l)) ∧
    (∀ R ∈ D₀, IsLogRegular (pullback (T.X' i).F.X (T.X' i).F.π) R ∧ IsPrincipalAt (pullback (T.X' i).F.X I) R ∧
      IsPrincipalAt (pullback (T.X' i).F.X s₀) R) ∧
    (∀ l, ∀ R ∈ D l, IsLogRegular (pullback (T.X' i).F.X (T.X' i).F.π) R ∧ IsPrincipalAt (pullback (T.X' i).F.X I) R) ∧
    (∀ w ∈ U₀, ∃ R ∈ D₀, w.IsCentredAt R) ∧
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ I w → ∃ m', IsCoherentIdeal (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) m' ∧
      (T.X' i).F.G.IsHomogeneousIdeal (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) m' ∧
      (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m' R) ∧
      ∃ R ∈ D₀, R ∈ normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F s₀) m₀) m' ∧ w.IsCentredAt R) ∧
    ∀ l, (∀ w ∈ U l, ∃ R ∈ D l, w.IsCentredAt R) ∧
      ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a' → ∃ R ∈ D l, R ∈ D₀ ∧ w.IsCentredAt R
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def ExistsLeafDomains : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i n : ℕ) (s₀ ψn ψd : IdealSheaf k (T.Kf i))
    (s : Fin n → IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i))),
    IsStableOnCube V t B T i s₀ → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → (∀ l, IsStableOnCube V t B T i (s l)) →
    U₀ ⊆ (T.X' i).F.normSphere → (∀ l, U l ⊆ (T.X' i).F.normSphere) →
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψd w) →
    (∀ l, ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a →
      w ∈ U₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) s₀ w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ (s l) w) →
    ∃ (m₀ e₀ : IdealSheaf k (T.Kf i)) (e : Fin n → IdealSheaf k (T.Kf i)) (Vl Ol : Fin n → PointSpace k (T.Kf i)),
      IsLeafDomainData V t B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol

def DescentDomainsOfLeafDomains : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i n : ℕ) (s₀ I ψn ψd : IdealSheaf k (T.Kf i))
    (s : Fin n → IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a' a : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i))) (U : Fin n → Set (LocalSeminorm k (T.Kf i)))
    (m₀ e₀ : IdealSheaf k (T.Kf i)) (e : Fin n → IdealSheaf k (T.Kf i)) (Vl Ol : Fin n → PointSpace k (T.Kf i)),
    IsStableOnCube V t B T i s₀ → IsStableOnCube V t B T i I → IsStableOnCube V t B T i ψn → IsStableOnCube V t B T i ψd → (∀ l, IsStableOnCube V t B T i (s l)) →
    1 ≤ Dn → 1 ≤ Dd → a' < a → U₀ ⊆ (T.X' i).F.normSphere → (∀ l, U l ⊆ (T.X' i).F.normSphere) →
    (∀ w ∈ U₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ ψd w) →
    (∀ l, ∀ w ∈ U l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψn w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) ψd w) →
    (∀ l, ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a →
      w ∈ U₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F (s l) s₀ w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀ (s l) w) →
    IsLeafDomainData V t B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol →
    ExistsDescentDomainsInLogBlowup V t B T i n s₀ I ψn ψd Dn Dd a' U₀ U m₀
end

end DescentDomains
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
