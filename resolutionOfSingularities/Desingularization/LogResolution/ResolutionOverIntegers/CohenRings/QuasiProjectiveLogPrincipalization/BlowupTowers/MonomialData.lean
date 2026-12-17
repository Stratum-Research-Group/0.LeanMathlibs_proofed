import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartRingLift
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
universe u

namespace CommonApproximation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm
section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {mΛ : ℕ} {tΛ : Fin mΛ → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.MonomialDataAt (X : UntiltPoint V k K' tΛ) {n : ℕ} (s : Finset (Fin n)) (x : Fin n → K') (T : K')
    (e : Fin n → WittVector p O)
    (τ : Fin n → O) (w : Fin n → (WittVector p O)ˣ) (c : O) : Prop where
  xR : ∀ i, x i ∈ X.R
  xe : ∀ i ∈ s, untiltMap V X.ξ (e i) = X.η ⟨x i, xR i⟩
  ew : ∀ i ∈ s, e i = WittVector.teichmuller p (τ i) * w i
  τ0 : ∀ i ∈ s, τ i ≠ 0
  T_mem : T ∈ X.R
  Te : untiltMap V X.ξ (WittVector.teichmuller p c) = X.η ⟨T, T_mem⟩
  c0 : c ≠ 0

variable {X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tΛ} {n : ℕ} {s : Finset (Fin n)} {x : Fin n → K'} {T : K'} {e : Fin n → WittVector p O}
  {τ : Fin n → O} {w : Fin n → (WittVector p O)ˣ} {c : O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltMap_prod_pow_mul_teichmuller_pow (hD : MonomialDataAt X s x T e τ w c) (kk : Fin n → ℕ) (hk : ∀ i, i ∉ s → kk i = 0) (kb : ℕ) :
    untiltMap V X.ξ ((∏ i, e i ^ kk i) * WittVector.teichmuller p c ^ kb) =
      (∏ i, X.η ⟨x i, hD.xR i⟩ ^ kk i) * X.η ⟨T, hD.T_mem⟩ ^ kb := by
  rw [map_mul, map_prod, map_pow, hD.Te]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · rw [map_pow, hD.xe i hi]
  · rw [hk i hi, pow_zero, pow_zero, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltNorm_prod_pow_mul_teichmuller_pow (hD : MonomialDataAt X s x T e τ w c) (kk : Fin n → ℕ) (hk : ∀ i, i ∉ s → kk i = 0) (kb : ℕ) :
    untiltNorm V X.ξ ((∏ i, e i ^ kk i) * WittVector.teichmuller p c ^ kb) = V.v ((∏ i, τ i ^ kk i) * c ^ kb) := by
  rw [prod_pow_eq_teichmuller_mul_prod_units s e τ w hD.ew kk hk, ← map_pow, mul_right_comm, ← map_mul]
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit (ChartDistanceProperties.untiltNormIsValuation V) X.dist _ (Units.isUnit _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.valuation_prod_pow_mul_pow_ne_zero (hD : MonomialDataAt X s x T e τ w c) (kk : Fin n → ℕ) (hk : ∀ i, i ∉ s → kk i = 0) (kb : ℕ) :
    V.v ((∏ i, τ i ^ kk i) * c ^ kb) ≠ 0 := by
  rw [map_mul, map_prod, map_pow]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => ?_)) (pow_ne_zero _ ?_)
  · by_cases hi : i ∈ s
    · rw [map_pow]; exact pow_ne_zero _ (fun h => hD.τ0 i hi (V.eq_zero _ h))
    · rw [hk i hi, pow_zero, map_one]; exact one_ne_zero
  · exact fun h => hD.c0 (V.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.eval_mul_eq_of_isLaurentMonomial (hD : MonomialDataAt X s x T e τ w c) (a : Fin n → ℤ) (b : ℤ) {m : K'} (hmR : m ∈ X.R)
    (hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial x T a b m) :
    X.η ⟨m, hmR⟩ * ((∏ i, X.η ⟨x i, hD.xR i⟩ ^ (-a i).toNat) * X.η ⟨T, hD.T_mem⟩ ^ (-b).toNat) =
      (∏ i, X.η ⟨x i, hD.xR i⟩ ^ (a i).toNat) * X.η ⟨T, hD.T_mem⟩ ^ b.toNat := by
  have e1 : (⟨m, hmR⟩ : X.R) * ((∏ i, (⟨x i, hD.xR i⟩ : X.R) ^ (-a i).toNat) * (⟨T, hD.T_mem⟩ : X.R) ^ (-b).toNat) =
      (∏ i, (⟨x i, hD.xR i⟩ : X.R) ^ (a i).toNat) * (⟨T, hD.T_mem⟩ : X.R) ^ b.toNat := by
    apply Subtype.ext
    push_cast
    exact hm
  have e2 := congrArg X.η e1
  simpa only [map_mul, map_prod, map_pow] using e2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_eval_mul_of_isLaurentMonomial (hD : MonomialDataAt X s x T e τ w c) (a : Fin n → ℤ) (ha : ∀ i, i ∉ s → a i = 0) (b : ℤ) {m : K'}
    (hmR : m ∈ X.R) (hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial x T a b m) :
    untiltFieldNorm V X.ξ (X.η ⟨m, hmR⟩) * V.v ((∏ i, τ i ^ (-a i).toNat) * c ^ (-b).toNat) =
      V.v ((∏ i, τ i ^ (a i).toNat) * c ^ b.toNat) := by
  have hk1 : ∀ i, i ∉ s → (-a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have hk2 : ∀ i, i ∉ s → (a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have e := congrArg (untiltFieldNorm V X.ξ) (eval_mul_eq_of_isLaurentMonomial hD a b hmR hm)
  rw [untiltFieldNorm_mul X.dist, ← untiltMap_prod_pow_mul_teichmuller_pow hD _ hk1, ← untiltMap_prod_pow_mul_teichmuller_pow hD _ hk2, untiltFieldNorm_untiltMap X.dist, untiltFieldNorm_untiltMap X.dist, untiltNorm_prod_pow_mul_teichmuller_pow hD _ hk1,
    untiltNorm_prod_pow_mul_teichmuller_pow hD _ hk2] at e
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.exists_mul_eq_of_untiltFieldNorm_le_one (hD : MonomialDataAt X s x T e τ w c) (a : Fin n → ℤ) (ha : ∀ i, i ∉ s → a i = 0) (b : ℤ) {m : K'}
    (hmR : m ∈ X.R) (hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial x T a b m) (hle : untiltFieldNorm V X.ξ (X.η ⟨m, hmR⟩) ≤ 1) :
    ∃ z : O, z * ((∏ i, τ i ^ (-a i).toNat) * c ^ (-b).toNat) = (∏ i, τ i ^ (a i).toNat) * c ^ b.toNat := by
  have e := untiltFieldNorm_eval_mul_of_isLaurentMonomial hD a ha b hmR hm
  obtain ⟨z, hz⟩ := V.dvd_of_le ((∏ i, τ i ^ (a i).toNat) * c ^ b.toNat) ((∏ i, τ i ^ (-a i).toNat) * c ^ (-b).toNat)
    (by rw [← e]; exact mul_le_of_le_one_left (by positivity) hle)
  exact ⟨z, by rw [hz, mul_comm]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltMap_teichmuller_mul_prod_units_eq_eval (hD : MonomialDataAt X s x T e τ w c) (a : Fin n → ℤ) (ha : ∀ i, i ∉ s → a i = 0) (b : ℤ) {m : K'}
    (hmR : m ∈ X.R) (hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial x T a b m) (z : O)
    (hz : z * ((∏ i, τ i ^ (-a i).toNat) * c ^ (-b).toNat) = (∏ i, τ i ^ (a i).toNat) * c ^ b.toNat) :
    untiltMap V X.ξ (WittVector.teichmuller p z * ((∏ i, w i ^ a i : (WittVector p O)ˣ) : WittVector p O)) =
      X.η ⟨m, hmR⟩ := by
  have hk1 : ∀ i, i ∉ s → (-a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have hk2 : ∀ i, i ∉ s → (a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have hM := isLaurentMonomialEq_teichmuller_mul_prod_units s e τ w hD.ew a ha b c z hz
  unfold RelativeCloseness.IsLaurentMonomialEq at hM
  have e1 := congrArg (untiltMap V X.ξ) hM
  rw [map_mul, untiltMap_prod_pow_mul_teichmuller_pow hD _ hk1, untiltMap_prod_pow_mul_teichmuller_pow hD _ hk2] at e1
  have e2 := eval_mul_eq_of_isLaurentMonomial hD a b hmR hm
  set D := (∏ i, X.η ⟨x i, hD.xR i⟩ ^ (-a i).toNat) * X.η ⟨T, hD.T_mem⟩ ^ (-b).toNat with hDdef
  have hD0 : untiltFieldNorm V X.ξ D ≠ 0 := by
    rw [hDdef, ← untiltMap_prod_pow_mul_teichmuller_pow hD _ hk1, untiltFieldNorm_untiltMap X.dist, untiltNorm_prod_pow_mul_teichmuller_pow hD _ hk1]
    exact valuation_prod_pow_mul_pow_ne_zero hD _ hk1 _
  have e3 : (untiltMap V X.ξ (WittVector.teichmuller p z * ((∏ i, w i ^ a i : (WittVector p O)ˣ) : WittVector p O))
      - X.η ⟨m, hmR⟩) * D = 0 := by
    rw [sub_mul, e1, e2, sub_self]
  have e4 := congrArg (untiltFieldNorm V X.ξ) e3
  rw [untiltFieldNorm_mul X.dist, (untiltFieldNorm_eq_zero_iff X.dist 0).2 rfl] at e4
  exact sub_eq_zero.1 ((untiltFieldNorm_eq_zero_iff X.dist _).1 ((mul_eq_zero.1 e4).resolve_right hD0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.eval_x_ne_zero (hD : MonomialDataAt X s x T e τ w c) (i : Fin n) (hi : i ∈ s) : X.η ⟨x i, hD.xR i⟩ ≠ 0 := by
  intro h0
  have e1 := untiltFieldNorm_untiltMap X.dist (e i)
  rw [hD.xe i hi, h0, (untiltFieldNorm_eq_zero_iff X.dist 0).2 rfl, hD.ew i hi,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit (ChartDistanceProperties.untiltNormIsValuation V) X.dist _ (Units.isUnit _)] at e1
  exact hD.τ0 i hi (V.eq_zero _ e1.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.eval_T_ne_zero (hD : MonomialDataAt X s x T e τ w c) : X.η ⟨T, hD.T_mem⟩ ≠ 0 := by
  intro h0
  have e1 := untiltFieldNorm_untiltMap X.dist (WittVector.teichmuller p c)
  rw [hD.Te, h0, (untiltFieldNorm_eq_zero_iff X.dist 0).2 rfl, (ChartDistanceProperties.untiltNormIsValuation V X.ξ X.dist).1 c] at e1
  exact hD.c0 (V.eq_zero _ e1.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.mem_support_of_isLaurentMonomial (hD : MonomialDataAt X s x T e τ w c) (hxi : ∀ i ∈ s, (x i)⁻¹ ∈ X.R) (hTi : T⁻¹ ∈ X.R) (a : Fin n → ℤ)
    (ha : ∀ i, i ∉ s → a i = 0) (b : ℤ) {m : K'} (hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial x T a b m) : m ∈ X.R := by
  have hk1 : ∀ i, i ∉ s → (-a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
  have hx0 : ∀ i ∈ s, x i ≠ 0 := by
    intro i hi h0
    apply eval_x_ne_zero hD i hi
    have : (⟨x i, hD.xR i⟩ : X.R) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hT0 : T ≠ 0 := by
    intro h0
    apply eval_T_ne_zero hD
    have : (⟨T, hD.T_mem⟩ : X.R) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hD0 : (∏ i, x i ^ (-a i).toNat) * T ^ (-b).toNat ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => ?_)) (pow_ne_zero _ hT0)
    by_cases hi : i ∈ s
    · exact pow_ne_zero _ (hx0 i hi)
    · rw [hk1 i hi, pow_zero]; exact one_ne_zero
  have hm' : m = ((∏ i, x i ^ (a i).toNat) * T ^ b.toNat) *
      ((∏ i, (x i)⁻¹ ^ (-a i).toNat) * T⁻¹ ^ (-b).toNat) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial at hm
    rw [← hm, Finset.prod_congr rfl (fun i _ => inv_pow (x i) (-a i).toNat), Finset.prod_inv_distrib, inv_pow,
      ← mul_inv, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
  rw [hm']
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (hD.xR i) _))
    (Subalgebra.pow_mem _ hD.T_mem _)) (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun i _ => ?_))
    (Subalgebra.pow_mem _ hTi _))
  by_cases hi : i ∈ s
  · exact Subalgebra.pow_mem _ (hxi i hi) _
  · rw [hk1 i hi, pow_zero]; exact Subalgebra.one_mem _
end
end CommonApproximation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
