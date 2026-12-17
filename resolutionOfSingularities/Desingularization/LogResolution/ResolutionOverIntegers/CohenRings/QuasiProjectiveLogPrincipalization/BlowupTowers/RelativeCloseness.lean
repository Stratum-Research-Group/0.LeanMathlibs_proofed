import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LaurentMonomialCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace RelativeCloseness
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.IsRelativelyClose (ξ : WittVector p O) (d : ℝ≥0) (x x' : WittVector p O) : Prop :=
  untiltNorm V ξ (x' - x) ≤ d * untiltNorm V ξ x

variable {V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ 0 = 0 :=
  ((ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_mul {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x * y) = untiltNorm V ξ x * untiltNorm V ξ y :=
  (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_add_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x + y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) :=
  (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_sub_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  rw [sub_eq_add_neg, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_neg V hξ y]
  exact norm_add_le hξ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_refl {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (d : ℝ≥0) (x : WittVector p O) :
    IsRelativelyClose V ξ d x x := by
  unfold IsRelativelyClose
  rw [sub_self, norm_zero hξ]
  positivity

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_eq_of_close {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1)
    {x x' : WittVector p O} (h : IsRelativelyClose V ξ d x x') :
    untiltNorm V ξ x' = untiltNorm V ξ x := by
  rcases eq_zero_or_pos (untiltNorm V ξ x) with h0 | hpos
  · have h1 : untiltNorm V ξ (x' - x) ≤ 0 := by
      have := h
      unfold IsRelativelyClose at this
      rwa [h0, mul_zero] at this
    have h2 := norm_add_le hξ (x' - x) x
    rw [sub_add_cancel] at h2
    have h3 : untiltNorm V ξ x' ≤ 0 := h2.trans (max_le h1 h0.le)
    rw [h0]
    exact le_antisymm h3 (by positivity)
  · refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_eq_of_untiltNorm_sub_lt V hξ (lt_of_le_of_lt h ?_)
    calc d * untiltNorm V ξ x < 1 * untiltNorm V ξ x := mul_lt_mul_of_pos_right hd hpos
      _ = untiltNorm V ξ x := one_mul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_mul {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1)
    {x x' y y' : WittVector p O} (hx : IsRelativelyClose V ξ d x x')
    (hy : IsRelativelyClose V ξ d y y') : IsRelativelyClose V ξ d (x * y) (x' * y') := by
  unfold IsRelativelyClose
  have e : x' * y' - x * y = x' * (y' - y) + (x' - x) * y := by ring
  rw [e]
  refine (norm_add_le hξ _ _).trans (max_le ?_ ?_)
  · rw [norm_mul hξ, norm_eq_of_close hξ hd hx, norm_mul hξ]
    calc untiltNorm V ξ x * untiltNorm V ξ (y' - y) ≤ untiltNorm V ξ x * (d * untiltNorm V ξ y) := by
          gcongr; exact hy
      _ = d * (untiltNorm V ξ x * untiltNorm V ξ y) := by ring
  · rw [norm_mul hξ, norm_mul hξ]
    calc untiltNorm V ξ (x' - x) * untiltNorm V ξ y ≤ (d * untiltNorm V ξ x) * untiltNorm V ξ y := by
          gcongr; exact hx
      _ = d * (untiltNorm V ξ x * untiltNorm V ξ y) := by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1)
    {x x' : WittVector p O} (hx : IsRelativelyClose V ξ d x x') (k : ℕ) :
    IsRelativelyClose V ξ d (x ^ k) (x' ^ k) := by
  induction k with
  | zero => simpa using close_refl hξ d (1 : WittVector p O)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact close_mul hξ hd ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_prod {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1) {ι : Type*}
    (s : Finset ι) (f f' : ι → WittVector p O)
    (h : ∀ i ∈ s, IsRelativelyClose V ξ d (f i) (f' i)) : IsRelativelyClose V ξ d (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using close_refl hξ d (1 : WittVector p O)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact close_mul hξ hd (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_prod_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1) {n : ℕ}
    (x x' : Fin n → WittVector p O) (k : Fin n → ℕ)
    (h : ∀ i, k i ≠ 0 → IsRelativelyClose V ξ d (x i) (x' i)) :
    IsRelativelyClose V ξ d (∏ i, x i ^ k i) (∏ i, x' i ^ k i) := by
  refine close_prod hξ hd _ _ _ (fun i _ => ?_)
  by_cases hk : k i = 0
  · rw [hk, pow_zero, pow_zero]
    exact close_refl hξ d 1
  · exact close_pow hξ hd (h i hk) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.norm_prod_pow_pos {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} (x : Fin n → WittVector p O)
    (k : Fin n → ℕ)
    (h : ∀ i, k i ≠ 0 → 0 < untiltNorm V ξ (x i)) : 0 < untiltNorm V ξ (∏ i, x i ^ k i) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_prod V hξ]
  refine Finset.prod_pos (fun i _ => ?_)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow V hξ]
  by_cases hk : k i = 0
  · rw [hk, pow_zero]
    exact one_pos
  · exact pow_pos (h i hk) _

end
end RelativeCloseness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace RelativeCloseness
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RelativeCloseness.close_of_laurentMonomial_eq {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {d : ℝ≥0} (hd : d < 1) {n : ℕ}
    (x x' : Fin n → WittVector p O) (cc : WittVector p O)
    (a : Fin n → ℤ) (b : ℤ) {y y' : WittVector p O} (hx : ∀ i, a i ≠ 0 → IsRelativelyClose V ξ d (x i) (x' i))
    (hpos : ∀ i, a i ≠ 0 → 0 < untiltNorm V ξ (x i)) (hy : IsLaurentMonomialEq x cc a b y)
    (hy' : IsLaurentMonomialEq x' cc a b y') :
    IsRelativelyClose V ξ d y y' := by
  unfold IsLaurentMonomialEq at hy hy'
  have km : ∀ i, (-a i).toNat ≠ 0 → a i ≠ 0 := fun i h h0 => h (by rw [h0]; rfl)
  have kp : ∀ i, (a i).toNat ≠ 0 → a i ≠ 0 := fun i h h0 => h (by rw [h0]; rfl)
  set D := (∏ i, x i ^ (-a i).toNat) * cc ^ (-b).toNat with hDdef
  set D' := (∏ i, x' i ^ (-a i).toNat) * cc ^ (-b).toNat with hD'def
  set Nn := (∏ i, x i ^ (a i).toNat) * cc ^ b.toNat with hNdef
  set Nn' := (∏ i, x' i ^ (a i).toNat) * cc ^ b.toNat with hN'def
  have hD : IsRelativelyClose V ξ d D D' :=
    close_mul hξ hd (close_prod_pow hξ hd x x' _ (fun i h => hx i (km i h))) (close_refl hξ d _)
  have hN : IsRelativelyClose V ξ d Nn Nn' :=
    close_mul hξ hd (close_prod_pow hξ hd x x' _ (fun i h => hx i (kp i h))) (close_refl hξ d _)
  have hDeq : untiltNorm V ξ D' = untiltNorm V ξ D := norm_eq_of_close hξ hd hD
  have hNy : untiltNorm V ξ Nn = untiltNorm V ξ y * untiltNorm V ξ D := by rw [← hy, norm_mul hξ]
  have key : (y' - y) * (D * D') = (Nn' - Nn) * D - Nn * (D' - D) := by
    linear_combination D * hy' - D' * hy
  have hb : untiltNorm V ξ (y' - y) * (untiltNorm V ξ D * untiltNorm V ξ D) ≤
      d * untiltNorm V ξ y * (untiltNorm V ξ D * untiltNorm V ξ D) := by
    have e1 : untiltNorm V ξ ((y' - y) * (D * D')) =
        untiltNorm V ξ (y' - y) * (untiltNorm V ξ D * untiltNorm V ξ D) := by
      rw [norm_mul hξ, norm_mul hξ, hDeq]
    rw [← e1, key]
    refine (norm_sub_le hξ _ _).trans (max_le ?_ ?_)
    · rw [norm_mul hξ]
      calc untiltNorm V ξ (Nn' - Nn) * untiltNorm V ξ D ≤ (d * untiltNorm V ξ Nn) * untiltNorm V ξ D := by
            gcongr; exact hN
        _ = _ := by rw [hNy]; ring
    · rw [norm_mul hξ]
      calc untiltNorm V ξ Nn * untiltNorm V ξ (D' - D) ≤ untiltNorm V ξ Nn * (d * untiltNorm V ξ D) := by
            gcongr; exact hD
        _ = _ := by rw [hNy]; ring
  rcases eq_zero_or_pos (untiltNorm V ξ D) with h0 | hDpos
  · exfalso
    have hN0 : untiltNorm V ξ Nn = 0 := by rw [hNy, h0, mul_zero]
    have hxm := norm_prod_pow_pos hξ x (fun i => (-a i).toNat) (fun i h => hpos i (km i h))
    have hxp := norm_prod_pow_pos hξ x (fun i => (a i).toNat) (fun i h => hpos i (kp i h))
    have hD0 : untiltNorm V ξ (∏ i, x i ^ (-a i).toNat) * untiltNorm V ξ cc ^ (-b).toNat = 0 := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow V hξ, ← norm_mul hξ]
      exact h0
    rcases mul_eq_zero.1 hD0 with h1 | h1
    · exact hxm.ne' h1
    · obtain ⟨-, hbne⟩ := pow_eq_zero_iff'.1 h1
      have hbt : b.toNat = 0 := by omega
      have hN0' : untiltNorm V ξ Nn = untiltNorm V ξ (∏ i, x i ^ (a i).toNat) := by
        rw [hNdef, hbt, pow_zero, mul_one]
      rw [hN0'] at hN0
      exact hxp.ne' hN0
  · unfold IsRelativelyClose
    have hDD : 0 < untiltNorm V ξ D * untiltNorm V ξ D := mul_pos hDpos hDpos
    exact le_of_mul_le_mul_right hb hDD

end
end RelativeCloseness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
