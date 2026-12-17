import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusTowerHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzBoundForTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.OrderConditionTorusFrames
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.OrderGrowthOnTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.OrderGrowthOnTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

namespace TorusFrameOrderReduction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.OrderGrowthOnTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.supIdealNormOnBall_mono {W W' A : PointSpace Λ K} {g : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K t} {r r' : ℝ} {b b' : Bool}
    (hb : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A g Q ≤ 1)
    (h : ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q r.toNNReal b →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W') (AlgHom.id Λ K) P Q r'.toNNReal b') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F W A g P r b ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F W' A g P r' b' := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall
  apply sSup_le_sSup_of_subset_of_le_one
  · rintro x ⟨Q, hQ, rfl⟩; exact ⟨Q, h Q hQ, rfl⟩
  · rintro x ⟨Q, -, rfl⟩; exact hb Q
  · rintro x ⟨Q, -, rfl⟩; exact WindowHypotheses.untiltIdealNorm_nonneg _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.inBall_false_of_inBall_true {W : PointSpace Λ K} {P Q : UntiltPoint Vp Λ K t} {r : NNReal}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q r true) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q r false := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := h
  refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
  simp only [if_true] at h4
  simp only [Bool.false_eq_true, if_false]
  exact h4.le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.supIdealNormOnBall_nonneg {W A : PointSpace Λ K} {g : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K t} {r : ℝ} {b : Bool} :
    0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F W A g P r b :=
  Real.sSup_nonneg (by rintro x ⟨Q, -, rfl⟩; exact WindowHypotheses.untiltIdealNorm_nonneg _ _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.supIdealNormOnBall_le_one {W A : PointSpace Λ K} {g : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K t} {r : ℝ} {b : Bool}
    (hb : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A g Q ≤ 1) : supIdealNormOnBall F W A g P r b ≤ 1 :=
  Real.sSup_le (by rintro x ⟨Q, -, rfl⟩; exact hb Q) zero_le_one

end
end TorusFrameOrderReduction

namespace TorusFrameOrderReduction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.OrderGrowthOnTower
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.isMonomialTimesVanishingParameterAt_of_tower (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ)
    [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ) (hG : BallSubsetNextLevelBall Λ p κ red s t φ) (hS : SchwarzBoundOnClosedBallsLtOne Λ p κ red s t φ) (hU : SupNextLevelLeMax Λ p κ red s t φ) (hF : OrderAtOfTowerSupBounds Λ p κ red s t φ)
    (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (hOP : StandardUntiltHypotheses Λ p κ red s t φ F Vp) (hAC : MonicPolynomialsHaveRoots Vp) (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ)
    (T If : IdealSheaf Λ K) (r₀ M M' L : ℕ) (tw : TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L)
    (hL1 : r₀ * M' + 1 ≤ L) (hL2 : r₀ * M' + L < r₀ * M) (P : UntiltPoint Vp Λ K t) (hPL : P ∈ boundaryPoints (Vp := Vp) (t := t) F (V L))
    (hpr : ∀ i < L, ∀ R ∈ V (i + 1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → IsPrincipalAt (pullback (V i) (J i)) R)
    (hgrow : HasBallGrowth F (V 0) (V 0) (pullback F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M'))
    (hPz : ∀ i ≤ L, P ∈ boundaryPoints (Vp := Vp) (t := t) F (V i)) (ha1 : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q ≤ 1)
    (htpos : 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P) (ht1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P < 1)
    (htpow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P) : IsMonomialTimesVanishingParameterAt F (V L) If P := by
  set t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P with htdef
  set g := pullback F.X If with hgdef
  have ht0 : 0 ≤ t := htpos.le
  have hP0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) g P = 0 := hgrow.1
  have hsB0 : ∀ i r b, 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P r b := fun i r b => supIdealNormOnBall_nonneg F
  have hsB1 : ∀ i r b, supIdealNormOnBall F (V i) (V 0) g P r b ≤ 1 := fun i r b => supIdealNormOnBall_le_one F ha1
  have hsch : ∀ i ≤ L, ∀ c, HasBallGrowth F (V i) (V 0) g P c → ∃ ℓ, c ≤ ℓ ∧ 0 ≤ ℓ ∧ HasBallGrowth F (V i) (V 0) g P ℓ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P t false ≤ max (ℓ * t) (supIdealNormOnBall F (V i) (V 0) g P 1 true * t ^ 2) := by
    intro i hi c hc
    obtain ⟨ℓ, hℓ0, hgℓ, hb⟩ := hS K j F O Vp hOP hAC V I J D T If r₀ M L tw i hi P (hPz i hi) hP0
    refine ⟨ℓ, le_of_forall_mul_le_max hℓ0 (hsB0 i 1 true) fun r hr0 hr1 => ?_, hℓ0, hgℓ, hb t htpos ht1⟩
    calc c * r ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P r true := hc.2 r hr0 hr1.le
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P r false := supIdealNormOnBall_mono F ha1 (fun Q hQ => inBall_false_of_inBall_true F hQ)
      _ ≤ _ := hb r hr0 hr1
  have hgr : ∀ i < L, ∀ c, HasBallGrowth F (V i) (V 0) g P c → HasBallGrowth F (V (i + 1)) (V 0) g P (t * c) := by
    intro i hi c hc
    refine ⟨hc.1, fun r hr0 hr1 => ?_⟩
    have htr0 : 0 < t * r := mul_pos htpos hr0
    have htr1 : t * r ≤ 1 := by nlinarith
    calc t * c * r = c * (t * r) := by ring
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P (t * r) true := hc.2 _ htr0 htr1
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V (i + 1)) (V 0) g P r true := supIdealNormOnBall_mono F ha1 (fun Q hQ =>
          hG K j F O Vp hOP hAC V I J D T If r₀ M L tw i hi P (hPz (i + 1) hi) r hr0 hr1 Q hQ)
  have hclaim : ∀ i ≤ L, ∃ c, HasBallGrowth F (V i) (V 0) g P c ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) g P 1 true * t ^ (r₀ * M' - i) ≤ c ∧ t ^ (i + r₀ * M') ≤ c := by
    intro i
    induction i with
    | zero =>
      intro _
      have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M' = t ^ (r₀ * M') := by rw [← htpow, ← pow_mul]
      refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M', hgrow, ?_, ?_⟩
      · rw [e, Nat.sub_zero]
        calc _ ≤ 1 * t ^ (r₀ * M') := mul_le_mul_of_nonneg_right (hsB1 0 1 true) (pow_nonneg ht0 _)
          _ = _ := one_mul _
      · rw [e, Nat.zero_add]
    | succ i ih =>
      intro hi
      obtain ⟨c, hc, hc1, hc2⟩ := ih (by omega)
      obtain ⟨ℓ, hcℓ, hℓ0, hgℓ, hb⟩ := hsch i (by omega) c hc
      have hsup := hU K j F O Vp hOP hAC V I J D T If r₀ M L tw i (by omega) P (hPz (i + 1) hi)
        (fun R hR hcR => hpr i (by omega) R hR hcR)
      have hN : i + 1 + r₀ * M' ≤ r₀ * M := by omega
      obtain ⟨h1, h2⟩ := pow_bounds_succ_of_max_bounds htpos ht1.le (hsB0 i 1 true) (hsB0 (i + 1) 1 true) hcℓ hc1 hc2 hb hsup hN
      exact ⟨t * ℓ, hgr i (by omega) ℓ hgℓ, h1, h2⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨c, hc, hc1, hc2⟩ := hclaim (L' + 1) le_rfl
  rw [show r₀ * M' - (L' + 1) = 0 by omega, pow_zero, mul_one] at hc1
  have hcs : c ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := by
    have := hc.2 1 one_pos le_rfl; rwa [mul_one] at this
  have hcs' : c = supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := le_antisymm hcs hc1
  have hpos : 0 < supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := hcs' ▸ lt_of_lt_of_le (pow_pos htpos _) hc2
  obtain ⟨c', hc', hc1', -⟩ := hclaim L' (by omega)
  rw [show r₀ * M' - L' = 0 by omega, pow_zero, mul_one] at hc1'
  obtain ⟨ℓ, hcℓ, -, hgℓ, hb⟩ := hsch L' (by omega) c' hc'
  have hu : supIdealNormOnBall F (V L') (V 0) g P t false ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := by
    have h2 : t * ℓ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := by
      have := (hgr L' (by omega) ℓ hgℓ).2 1 one_pos le_rfl; rwa [mul_one] at this
    have h1 : supIdealNormOnBall F (V L') (V 0) g P 1 true * t ^ 2 ≤ ℓ * t := by
      have hsl : supIdealNormOnBall F (V L') (V 0) g P 1 true ≤ ℓ := hc1'.trans hcℓ
      have htt : t ^ 2 ≤ t := by nlinarith
      calc supIdealNormOnBall F (V L') (V 0) g P 1 true * t ^ 2 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V L') (V 0) g P 1 true * t :=
            mul_le_mul_of_nonneg_left htt (hsB0 _ _ _)
        _ ≤ ℓ * t := mul_le_mul_of_nonneg_right hsl ht0
    refine hb.trans (max_le ?_ (h1.trans ?_)) <;> linarith
  have hπM : t ^ (r₀ * M) < supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true := by
    have : t ^ (r₀ * M) < t ^ (L' + 1 + r₀ * M') := pow_lt_pow_right_of_lt_one₀ htpos ht1 (by omega)
    linarith
  have hgs : HasBallGrowth F (V (L' + 1)) (V 0) g P (supIdealNormOnBall F (V (L' + 1)) (V 0) g P 1 true) := hcs' ▸ hc
  exact hF K j F O Vp hOP hAC V I J D T If r₀ M (L' + 1) tw (by omega) P hPL
    (fun R hR hcR => hpr L' (by omega) R hR hcR) hgs hpos hu hπM
end TorusFrameOrderReduction

namespace TorusFrameOrderReduction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.OrderGrowthOnTower
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.orderReductionOnTorusFrames_of_supBounds (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ)
    [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ)
    (hG : BallSubsetNextLevelBall Λ p κ red s t φ) (hS : SchwarzBoundOnClosedBallsLtOne Λ p κ red s t φ) (hU : SupNextLevelLeMax Λ p κ red s t φ) (hF : OrderAtOfTowerSupBounds Λ p κ red s t φ) : OrderReductionOnTorusFrames Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC _hSF _hCy _hEK V I J D T If r₀ M M' L hw0 hIf hInv hloc hL1 hL2 hT P
    hPL hpr hgrow
  have tw : TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L := ⟨hw0, hIf, hInv, hloc, hT⟩
  have hst : ∀ i < L, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀ := by
    intro i hi R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT i hi).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ i ≤ L, ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P L le_rfl hPL.1.2.2.1
  have hPz : ∀ i ≤ L, P ∈ boundaryPoints (Vp := Vp) (t := t) F (V i) := fun i hi =>
    ⟨⟨hPL.1.1, hPL.1.2.1, hPc i hi, hPL.1.2.2.2⟩, hPL.2⟩
  obtain ⟨R₀, hR₀, hc₀⟩ := hPc 0 (Nat.zero_le _)
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 ⟨R₀, hR₀⟩
  have hg : IsCoherentIdeal (V 0) (pullback F.X If) := by
    obtain ⟨Wm, -, hVW⟩ := hw0.1
    exact (hI.pull_idl F.var ⟨subset_rfl, hVW.2⟩ (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf).1
  have ha1 : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q ≤ 1 := fun Q => TowerLevelBound.untiltIdealNorm_le_one hP hV0 hg Q
  have hO : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P) := ⟨rfl, fun _ => rfl⟩
  have wc := (GaussPoint.isCenter_iff_isCenteredAt hO).1 hc₀
  obtain ⟨m, hmM, em⟩ := hw0.2.2.2.2.2.1.2.2 R₀ hR₀
  have hπ := hw0.2.2.2.2.2.2.1 R₀ hR₀ m em
  have hmR : m ∈ R₀ := hmM.1
  have ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
    obtain ⟨⟨g', hg', e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton m) (Set.singleton_nonempty m)
      (Set.singleton_subset_iff.2 hmR) em
    rw [Set.mem_singleton_iff.1 hg'] at e; exact e
  have htπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m ^ r₀ := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, ← hP.norm_pull F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) F.idl ⟨R₀, hR₀, wc⟩]
    obtain ⟨⟨g', hg', e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton (m ^ r₀)) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (pow_mem hmR r₀)) hπ
    rw [Set.mem_singleton_iff.1 hg'] at e; rw [e]; exact WindowHypotheses.toFun_pow _ (wc.1 hmR) r₀
  have ht0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have htpow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by rw [ht, htπ]
  have hπ1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1 := hPL.2
  have hPX : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) F F.X := by
    obtain ⟨R', hR', hd⟩ := WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0 R₀ hR₀
    exact ⟨hPL.1.1, hPL.1.2.1, ⟨R', hR', BoundaryPointsOfOpenSubspace.isCenter_of_dominates hc₀ hd⟩, hPL.1.2.2.2⟩
  have hπ0 : 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
    exact hM.pos (hM.self F).1 (GaussPointExistence.isOpenSubspace_self F.var) F.idl (hM.self F).2.2.2 (GaussPoint.mem_boundaryTube_of_mem_untiltTube hO hPX).1
  have htpos : 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := by
    rcases ht0.eq_or_lt with h | h
    · exfalso
      rw [← h] at htpow
      rcases Nat.eq_zero_or_pos r₀ with hr | hr
      · rw [hr, pow_zero] at htpow; linarith
      · rw [zero_pow hr.ne'] at htpow; linarith
    · exact h
  have ht1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P < 1 := by
    by_contra h'
    have h1 := one_le_pow₀ (n := r₀) (not_lt.1 h')
    linarith
  exact isMonomialTimesVanishingParameterAt_of_tower Λ p κ red s t φ hG hS hU hF K (j + 1) F O Vp hOP hAC V I J D T If r₀ M M' L tw hL1 hL2 P hPL hpr hgrow hPz ha1
    htpos ht1 htpow
end TorusFrameOrderReduction

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.orderReductionOnTorusFrames_of_supBounds (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ)
    [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ)
    (hG : BallSubsetNextLevelBall Λ p κ red s t φ) (hS : SchwarzBoundOnClosedBallsLtOne Λ p κ red s t φ) (hU : SupNextLevelLeMax Λ p κ red s t φ) (hF : OrderAtOfTowerSupBounds Λ p κ red s t φ) : OrderReductionOnTorusFrames Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.orderReductionOnTorusFrames_of_supBounds Λ p κ red s t φ hV hI hM hP hG hS hU hF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
