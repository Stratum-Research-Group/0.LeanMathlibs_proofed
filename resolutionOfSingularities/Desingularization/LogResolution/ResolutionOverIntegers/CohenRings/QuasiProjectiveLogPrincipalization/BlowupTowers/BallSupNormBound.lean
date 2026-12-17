import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerOfLogBlowupSteps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CoherentNormsInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower
universe u

namespace LogBlowupTowerBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {om : UntiltPointRel Vp Λ K tb} {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTowerBound.ballSupNorm_le_untiltIdealNorm_of_isTowerOfLogBlowupSteps (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) (hNV : NormalizedBlowupIsVariety Λ) (h1 : RadiusHypothesisPersists F om eqv)
    (hsp : SchwarzLemmaOnRadiusBall (Vp := Vp) tb F eqv) (hsb : MemOwnClosedRadiusBall (Vp := Vp) tb F eqv) (hsh : ExistsTubePointSameCoherentNormsInUnitBall Vp tb F eqv)
    (hAC : MonicPolynomialsHaveRoots Vp) (hEK : EquivarianceIsPreserved F om eqv) {V V' : ℕ → PointSpace Λ K} {I J mm : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ}
    {T I₀ : IdealSheaf Λ K} {r₀ M L : ℕ} (hw0 : WindowHypotheses (p := p) F eqv (V 0) T r₀) (hq0 : F.IsAdmissibleIdeal (V 0) I₀)
    (hM0 : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V 0), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P) (hL : r₀ * M + 1 ≤ L + 1)
    (hT : IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ (L + 1))
    (P : UntiltPoint Vp Λ K tb) (hPL : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V (L + 1))) :
    ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P := by
  have hst := exists_dominated_of_mem_succ F hT
  have hPc : ∀ i ≤ L + 1, ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P (L + 1) le_rfl hPL.1.2.2.1
  have hPz : ∀ i ≤ L + 1, P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V i) := fun i hi =>
    ⟨⟨hPL.1.1, hPL.1.2.1, hPc i hi, hPL.1.2.2.2⟩, hPL.2⟩
  have hne : ∀ i ≤ L + 1, (V i).Nonempty := fun i hi => by
    obtain ⟨R, hR, -⟩ := hPc i hi; exact ⟨R, hR⟩
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have hW := windowHypotheses_pullback_of_isTowerOfLogBlowupSteps F hV hI hM hNV h1 hAC hEK hw0 hT hne
  have hVar : ∀ i ≤ L + 1, IsNormalVariety (V i) := fun i hi => WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM (hW i hi) (hne i hi)
  have hQi : ∀ i ≤ L + 1, F.IsAdmissibleIdeal (V i) (pullback (V 0) I₀) := by
    intro i hi
    have hwi := hW i hi
    obtain ⟨Wm, -, hVW⟩ := hwi.1
    have hoo : IsOpenSubspace (V i) (V i) := ⟨subset_rfl, hVW.2⟩
    obtain ⟨a, b, c⟩ := hI.pull_idl hV0 hoo (hov i hi) hq0.1
    refine ⟨a, c F.G hw0.2.2.1 hwi.2.2.1 hq0.2.1, ?_⟩
    intro R hR
    have e := hI.pull_pull (J := F.π) F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hVW hR) (hov i hi R hR)
    rw [← e]; exact b _ hq0.2.2 R hR
  have hN : ∀ i ≤ L + 1, ∀ Q' : UntiltPoint Vp Λ K tb, (∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ Q' := fun i hi Q' hc =>
    WindowHypotheses.untiltIdealNorm_pullback hP hV0 (hVar i hi) (hov i hi) hq0.1 Q' hc
  have hUntiltNormPullback : ∀ i ≤ L + 1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := fun i hi =>
    WindowHypotheses.untiltIdealNorm_pullback hP hV0 (hVar i hi) (hov i hi) hTidl P (hPc i hi)
  obtain ⟨R₀, hR₀, hc₀⟩ := hPc 0 (Nat.zero_le _)
  have hO : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P) := ⟨rfl, fun _ => rfl⟩
  have wc := (GaussPoint.isCenter_iff_isCenteredAt hO).1 hc₀
  obtain ⟨m, hmM, em⟩ := hw0.2.2.2.2.2.1.2.2 R₀ hR₀
  have hπ := hw0.2.2.2.2.2.2.1 R₀ hR₀ m em
  have hmR : m ∈ R₀ := hmM.1
  have ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton m) (Set.singleton_nonempty m)
      (Set.singleton_subset_iff.2 hmR) em
    rw [Set.mem_singleton_iff.1 hg] at e; exact e
  have htπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m ^ r₀ := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, ← hP.norm_pull F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) F.idl ⟨R₀, hR₀, wc⟩]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton (m ^ r₀)) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (pow_mem hmR r₀)) hπ
    rw [Set.mem_singleton_iff.1 hg] at e; rw [e]; exact WindowHypotheses.toFun_pow _ (wc.1 hmR) r₀
  have ht0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have ht1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ≤ 1 := by rw [ht]; exact (wc.2 m hmR).1
  have htpow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by rw [ht, htπ]
  have hbn : ∀ i (X : UntiltPoint Vp Λ K tb), 0 ≤ ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) X := by
    intro i X; unfold ballSupNorm; apply Real.sSup_nonneg; rintro x ⟨Q', -, rfl⟩; exact WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have hb : ∀ i < L + 1, ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P ≤ max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P * sSup {x | ∃ Q', InUnitBall (frameBoundaryIdeal F) (V i) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q'}) := by
    intro i hi
    have h : ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P ≤ max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) P)
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P *
          sSup {t | ∃ Q', InUnitBall (frameBoundaryIdeal F) (V i) P Q' ∧ t = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q'}) := by
      unfold ballSupNorm
      apply Real.sSup_le
      · rintro t ⟨Q, hQ, rfl⟩
        exact hsp hAC (V i) (pullback (V 0) T) (pullback (V 0) I₀) r₀ (hW i (by omega)) (hQi i (by omega)) P
          (hPz i (by omega)) Q hQ
      · exact le_max_of_le_left (WindowHypotheses.untiltIdealNorm_nonneg _ _ _)
    rwa [hN i (by omega) P (hPc i (by omega)), hUntiltNormPullback i (by omega)] at h
  have hs0 : sSup {x | ∃ Q', InUnitBall (frameBoundaryIdeal F) (V 0) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback (V 0) I₀) Q'} ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro x ⟨Q', ⟨R, hR, hS, -⟩, rfl⟩
    rw [hN 0 (Nat.zero_le _) Q' ⟨R, hR, hS.2.1⟩]
    exact WindowHypotheses.untiltIdealNorm_le_one_of_isCenter hP hV0 hq0.1 Q' ⟨R, hR, hS.2.1⟩
  have hs : ∀ i, i + 1 < L + 1 → sSup {x | ∃ Q', InUnitBall (frameBoundaryIdeal F) (V (i + 1)) P Q' ∧
      x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (i + 1)) (pullback (V 0) I₀) Q'} ≤ ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P := by
    intro i hi
    apply Real.sSup_le _ (hbn i P)
    rintro x ⟨Q', hQ', rfl⟩
    obtain ⟨Q₀, hQ₀z, hPQ₀, heqn⟩ := hsh hAC (V (i + 1)) (pullback (V 0) T) r₀ (hW (i + 1) (by omega)) P
      (hPz (i + 1) (by omega)) Q' hQ'
    rw [← heqn (pullback (V 0) I₀) (hQi (i + 1) (by omega)).1]
    have hc := WindowHypotheses.exists_isCenter_of_le_of_dominates hst Q₀ (i + 1) (by omega) hQ₀z.1.2.2.1
    have hQ₀i : Q₀ ∈ boundaryPoints (Vp := Vp) (t := tb) F (V i) := ⟨⟨hQ₀z.1.1, hQ₀z.1.2.1, hc i (by omega), hQ₀z.1.2.2.2⟩, hQ₀z.2⟩
    rw [hN (i + 1) (by omega) Q₀ (hc (i + 1) le_rfl), ← hN i (by omega) Q₀ (hc i (by omega))]
    have hlow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q₀ ≤ ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) Q₀ := by
      unfold ballSupNorm
      refine le_csSup ⟨1, ?_⟩ ⟨Q₀, hsb hAC (V i) (pullback (V 0) T) r₀ (hW i (by omega)) Q₀ hQ₀i, rfl⟩
      rintro x ⟨Q, -, rfl⟩; exact TowerLevelBound.untiltIdealNorm_le_one hP (hVar i (by omega)) (hQi i (by omega)).1 Q
    have hts := (hT i (by omega)).1
    have hJst := hts.2.2.2.2.2.1
    obtain ⟨Wm, hWm, hVW⟩ := (hW i (by omega)).1
    obtain ⟨R, hR, hub⟩ := hPQ₀
    obtain ⟨Rb, hRb, hdb⟩ := hst i (by omega) R hR
    have hJc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (J i) Q₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (J i) P :=
      untiltIdealNorm_eq_of_isPrincipalAt_of_dominates F hWm hVW (hVar i (by omega)) ⟨hJst.1, hJst.2.1, hJst.2.2.1⟩ hRb hdb hub.1 (seminorm_boundaryMonoid_eq_of_inIntrinsicUnitBall hub)
        ((hT i (by omega)).2.2 R hR)
    have h3 : ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) Q₀ ^ D i =
        ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P ^ D i := by
      rw [← hts.2.2.2.2.2.2 Q₀ hQ₀i, ← hts.2.2.2.2.2.2 P (hPz i (by omega)), hJc]
    have h4 := (pow_left_inj₀ (hbn i Q₀) (hbn i P) (by have := hts.2.2.2.2.1; omega)).1 h3
    linarith
  have hrec := WindowHypotheses.le_max_pow_of_le_max_mul (a := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P) (t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P)
    (s := fun i => sSup {x | ∃ Q', InUnitBall (frameBoundaryIdeal F) (V i) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q'})
    (b := fun i => ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P) (L := L + 1)
    (WindowHypotheses.untiltIdealNorm_nonneg _ _ _) ht0 ht1 hs0 hb hs
  have hfin := hrec L (by omega)
  have htL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (L + 1) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
    calc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (L + 1) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M) := pow_le_pow_of_le_one ht0 ht1 (by omega)
      _ = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀) ^ M := pow_mul _ _ _
      _ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M := by rw [htpow]
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P := hM0 P (hPz 0 (Nat.zero_le _))
  exact hfin.trans (max_le le_rfl htL)

end
end LogBlowupTowerBound
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
