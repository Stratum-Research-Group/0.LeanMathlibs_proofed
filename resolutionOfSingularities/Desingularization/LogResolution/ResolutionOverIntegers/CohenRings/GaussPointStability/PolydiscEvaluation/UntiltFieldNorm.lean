import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentOfPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_algebraMap_mk (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x)) = untiltNorm V ξ x := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hC ξ hξ
  rw [h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_mul (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (a b : UntiltField V ξ) :
    untiltFieldNorm V ξ (a * b) = untiltFieldNorm V ξ a * untiltFieldNorm V ξ b := (hC ξ hξ).2.2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.norm_add_le_max (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (a b : UntiltField V ξ) :
    untiltFieldNorm V ξ (a + b) ≤ max (untiltFieldNorm V ξ a) (untiltFieldNorm V ξ b) := (hC ξ hξ).2.2.2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.norm_eq_zero_iff (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (a : UntiltField V ξ) :
    untiltFieldNorm V ξ a = 0 ↔ a = 0 := (hC ξ hξ).2.2.2.2.1 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_zero (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) : untiltFieldNorm V ξ 0 = 0 := (norm_eq_zero_iff hC hξ 0).2 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_one (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) : untiltFieldNorm V ξ 1 = 1 := by
  have h := untiltFieldNorm_algebraMap_mk hC hξ 1
  rw [map_one, map_one] at h
  rw [h]
  have h2 := (hN ξ hξ).1 1
  rwa [map_one, map_one] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_pow (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (a : UntiltField V ξ) (n : ℕ) :
    untiltFieldNorm V ξ (a ^ n) = untiltFieldNorm V ξ a ^ n := by
  induction n with
  | zero => simp [untiltFieldNorm_one hC hN hξ]
  | succ n ih => rw [pow_succ, untiltFieldNorm_mul hC hξ, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_neg (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (a : UntiltField V ξ) :
    untiltFieldNorm V ξ (-a) = untiltFieldNorm V ξ a := by
  have h1 : untiltFieldNorm V ξ (-1) * untiltFieldNorm V ξ (-1) = 1 := by
    rw [← untiltFieldNorm_mul hC hξ, neg_one_mul, neg_neg, untiltFieldNorm_one hC hN hξ]
  have h2 : (untiltFieldNorm V ξ (-1) : ℝ) * untiltFieldNorm V ξ (-1) = 1 := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ untiltFieldNorm V ξ (-1) := NNReal.coe_nonneg _
  have h4 : (untiltFieldNorm V ξ (-1) : ℝ) = 1 := by nlinarith
  have h5 : untiltFieldNorm V ξ (-1) = 1 := by exact_mod_cast h4
  rw [neg_eq_neg_one_mul, untiltFieldNorm_mul hC hξ, h5, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_sum_le (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι) (F : ι → UntiltField V ξ) (r : ℝ≥0)
    (h : ∀ i ∈ s, untiltFieldNorm V ξ (F i) ≤ r) : untiltFieldNorm V ξ (∑ i ∈ s, F i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [untiltFieldNorm_zero hC hξ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max hC hξ _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.norm_le_one_of_mem_adjoin (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {L : Subalgebra k K'} (f : L →+* UntiltField V ξ) (s : Set K')
    (hsL : Algebra.adjoin k s ≤ L) (hk : ∀ r : k, untiltFieldNorm V ξ (f (algebraMap k L r)) ≤ 1)
    (hs : ∀ x ∈ s, ∀ hx : x ∈ L, untiltFieldNorm V ξ (f ⟨x, hx⟩) ≤ 1) :
    ∀ y (hy : y ∈ Algebra.adjoin k s), untiltFieldNorm V ξ (f ⟨y, hsL hy⟩) ≤ 1 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx _
  | algebraMap r => exact hk r
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hsL (add_mem hx hy)⟩ : L) = ⟨x, hsL hx⟩ + ⟨y, hsL hy⟩ := rfl
    rw [this, map_add]
    exact (norm_add_le_max hC hξ _ _).trans (max_le ihx ihy)
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hsL (mul_mem hx hy)⟩ : L) = ⟨x, hsL hx⟩ * ⟨y, hsL hy⟩ := rfl
    rw [this, map_mul, untiltFieldNorm_mul hC hξ]
    exact mul_le_one' ihx ihy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.norm_le_one_of_isIntegral (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) {T L : Subalgebra k K'}
    (hTL : T ≤ L) (f : L →+* UntiltField V ξ) (hT : ∀ y (hy : y ∈ T), untiltFieldNorm V ξ (f ⟨y, hTL hy⟩) ≤ 1)
    (x : K') (hx : x ∈ L) (hint : IsIntegral T x) : untiltFieldNorm V ξ (f ⟨x, hx⟩) ≤ 1 := by
  obtain ⟨P, hPm, hPe⟩ := hint
  let ι : T →+* L := (Subalgebra.inclusion hTL).toRingHom
  have hzero : Polynomial.eval₂ ι ⟨x, hx⟩ P = 0 := by
    apply Subtype.val_injective
    have h := Polynomial.hom_eval₂ P ι (L.val : L →+* K') ⟨x, hx⟩
    rw [ZeroMemClass.coe_zero]
    exact h.trans hPe
  set z := f ⟨x, hx⟩ with hz
  have hfz : Polynomial.eval₂ (f.comp ι) z P = 0 := by
    rw [hz, ← Polynomial.hom_eval₂, hzero, map_zero]
  by_contra hlt
  push Not at hlt
  set n := P.natDegree with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [Polynomial.Monic.natDegree_eq_zero hPm] at h0
    rw [h0, Polynomial.eval₂_one] at hfz
    have h1 := congrArg (untiltFieldNorm V ξ) hfz
    rw [untiltFieldNorm_one hC hN hξ, untiltFieldNorm_zero hC hξ] at h1
    exact one_ne_zero h1
  · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hn] at hfz
    have hcoef : P.coeff n = 1 := Polynomial.Monic.coeff_natDegree hPm
    rw [hcoef, map_one, one_mul] at hfz
    have hzn : z ^ n = -∑ i ∈ Finset.range n, (f.comp ι) (P.coeff i) * z ^ i :=
      eq_neg_of_add_eq_zero_right hfz
    set r := untiltFieldNorm V ξ z
    have hr1 : 1 ≤ r := hlt.le
    have hb : untiltFieldNorm V ξ (∑ i ∈ Finset.range n, (f.comp ι) (P.coeff i) * z ^ i) ≤ r ^ (n - 1) := by
      apply untiltFieldNorm_sum_le hC hξ
      intro i hi
      rw [untiltFieldNorm_mul hC hξ, untiltFieldNorm_pow hC hN hξ]
      have h1 : untiltFieldNorm V ξ ((f.comp ι) (P.coeff i)) ≤ 1 := hT _ (P.coeff i).2
      have h2 : r ^ i ≤ r ^ (n - 1) :=
        pow_le_pow_right₀ hr1 (by have := Finset.mem_range.mp hi; omega)
      calc untiltFieldNorm V ξ ((f.comp ι) (P.coeff i)) * r ^ i ≤ 1 * r ^ (n - 1) := mul_le_mul' h1 h2
        _ = r ^ (n - 1) := one_mul _
    have h3 : r ^ n ≤ r ^ (n - 1) := by
      rw [← untiltFieldNorm_pow hC hN hξ, hzn, untiltFieldNorm_neg hC hN hξ]; exact hb
    have h4 : r ^ (n - 1) < r ^ n := pow_lt_pow_right₀ hlt (by omega)
    exact absurd h3 (not_le.mpr h4)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
