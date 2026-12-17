import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RelativeCloseness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ConstantCoeffTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
universe u

namespace CommonApproximation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltMap (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : WittVector p O →+* UntiltField V ξ :=
  (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltMap_apply (ξ x : WittVector p O) :
    untiltMap V ξ x = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_untiltMap {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltFieldNorm V ξ (untiltMap V ξ x) = untiltNorm V ξ x := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  rw [untiltMap_apply, h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_mul {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z w : UntiltField V ξ) :
    untiltFieldNorm V ξ (z * w) = untiltFieldNorm V ξ z * untiltFieldNorm V ξ w :=
  (ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.2.1 z w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_eq_zero_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) : untiltFieldNorm V ξ z = 0 ↔ z = 0 :=
  (ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.2.2.2.1 z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltFieldNorm V ξ 1 = 1 := by
  have h := untiltFieldNorm_untiltMap hξ 1
  rw [map_one] at h
  rw [h]
  exact (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x < 1 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  refine ⟨fun h => ?_, fun h => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one (ChartDistanceProperties.untiltNormIsValuation V) hξ x h⟩
  by_contra hn
  have h1 : V.v (WittVector.constantCoeff x) = 1 := le_antisymm (V.le_one _) (not_lt.1 hn)
  have hu := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.isUnit_of_valuation_constantCoeff_eq_one V x h1
  rw [(ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 x hu] at h
  exact lt_irrefl _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.prod_pow_eq_teichmuller_mul_prod_units {n : ℕ} (s : Finset (Fin n)) (e : Fin n → WittVector p O) (τ : Fin n → O)
    (w : Fin n → (WittVector p O)ˣ)
    (he : ∀ i ∈ s, e i = WittVector.teichmuller p (τ i) * w i) (k : Fin n → ℕ)
    (hk : ∀ i, i ∉ s → k i = 0) :
    ∏ i, e i ^ k i = WittVector.teichmuller p (∏ i, τ i ^ k i) *
      ((∏ i, w i ^ k i : (WittVector p O)ˣ) : WittVector p O) := by
  rw [map_prod, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · rw [he i hi, mul_pow, map_pow, Units.val_pow_eq_pow_val]
  · rw [hk i hi, pow_zero, pow_zero, pow_zero, map_one, Units.val_one, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.isLaurentMonomialEq_teichmuller_mul_prod_units {n : ℕ} (s : Finset (Fin n)) (e : Fin n → WittVector p O) (τ : Fin n → O)
    (w : Fin n → (WittVector p O)ˣ)
    (he : ∀ i ∈ s, e i = WittVector.teichmuller p (τ i) * w i) (a : Fin n → ℤ)
    (ha : ∀ i, i ∉ s → a i = 0) (b : ℤ) (c z : O)
    (hz : z * ((∏ i, τ i ^ (-a i).toNat) * c ^ (-b).toNat) = (∏ i, τ i ^ (a i).toNat) * c ^ b.toNat) :
    RelativeCloseness.IsLaurentMonomialEq e (WittVector.teichmuller p c) a b
      (WittVector.teichmuller p z * ((∏ i, w i ^ a i : (WittVector p O)ˣ) : WittVector p O)) := by
  unfold RelativeCloseness.IsLaurentMonomialEq
  have hk1 : ∀ i, i ∉ s → (-a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have hk2 : ∀ i, i ∉ s → (a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  rw [prod_pow_eq_teichmuller_mul_prod_units s e τ w he _ hk1, prod_pow_eq_teichmuller_mul_prod_units s e τ w he _ hk2]
  have key1 : (∏ i, w i ^ a i : (WittVector p O)ˣ) * (∏ i, w i ^ (-a i).toNat) =
      ∏ i, w i ^ (a i).toNat := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => zpow_mul_pow_toNat_neg (w i) (a i))
  have key2 : WittVector.teichmuller p z * (WittVector.teichmuller p (∏ i, τ i ^ (-a i).toNat) *
      WittVector.teichmuller p c ^ (-b).toNat) =
      WittVector.teichmuller p (∏ i, τ i ^ (a i).toNat) * WittVector.teichmuller p c ^ b.toNat := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, hz]
  have key1' := congrArg (fun u : (WittVector p O)ˣ => (u : WittVector p O)) key1
  simp only [Units.val_mul] at key1'
  calc WittVector.teichmuller p z * ((∏ i, w i ^ a i : (WittVector p O)ˣ) : WittVector p O) *
        (WittVector.teichmuller p (∏ i, τ i ^ (-a i).toNat) *
          ((∏ i, w i ^ (-a i).toNat : (WittVector p O)ˣ) : WittVector p O) *
          WittVector.teichmuller p c ^ (-b).toNat)
      = (WittVector.teichmuller p z * (WittVector.teichmuller p (∏ i, τ i ^ (-a i).toNat) *
          WittVector.teichmuller p c ^ (-b).toNat)) *
          (((∏ i, w i ^ a i : (WittVector p O)ˣ) : WittVector p O) *
            ((∏ i, w i ^ (-a i).toNat : (WittVector p O)ˣ) : WittVector p O)) := by ring
    _ = WittVector.teichmuller p (∏ i, τ i ^ (a i).toNat) *
          ((∏ i, w i ^ (a i).toNat : (WittVector p O)ˣ) : WittVector p O) *
          WittVector.teichmuller p c ^ b.toNat := by
        rw [key2, key1']; ring
end
end CommonApproximation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
