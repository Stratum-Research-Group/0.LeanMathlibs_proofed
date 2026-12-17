import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentOfPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ x)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hC ξ hξ
  rw [h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ b := (hC ξ hξ).2.2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_add_le_max (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (a + b) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ b) := (hC ξ hξ).2.2.2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_eq_zero_iff (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ a = 0 ↔ a = 0 := (hC ξ hξ).2.2.2.2.1 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ 0 = 0 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_eq_zero_iff hC hξ 0).2 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ 1 = 1 := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk hC hξ 1
  rw [map_one, map_one] at h
  rw [h]
  have h2 := (hN ξ hξ).1 1
  rwa [map_one, map_one] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (a ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ a ^ n := by
  induction n with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ]
  | succ n ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_neg (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ a := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) = 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, neg_one_mul, neg_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ]
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) : ℝ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) = 1 := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) := NNReal.coe_nonneg _
  have h4 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) : ℝ) = 1 := by nlinarith
  have h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (-1) = 1 := by exact_mod_cast h4
  rw [neg_eq_neg_one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, h5, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_sum_le (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι) (F : ι → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (r : ℝ≥0)
    (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (F i) ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (∑ i ∈ s, F i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC hξ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_add_le_max hC hξ _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_le_one_of_mem_adjoin (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {L : Subalgebra k K'} (f : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (s : Set K')
    (hsL : Algebra.adjoin k s ≤ L) (hk : ∀ r : k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f (algebraMap k L r)) ≤ 1)
    (hs : ∀ x ∈ s, ∀ hx : x ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨x, hx⟩) ≤ 1) :
    ∀ y (hy : y ∈ Algebra.adjoin k s), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y, hsL hy⟩) ≤ 1 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx _
  | algebraMap r => exact hk r
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hsL (add_mem hx hy)⟩ : L) = ⟨x, hsL hx⟩ + ⟨y, hsL hy⟩ := rfl
    rw [this, map_add]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_add_le_max hC hξ _ _).trans (max_le ihx ihy)
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hsL (mul_mem hx hy)⟩ : L) = ⟨x, hsL hx⟩ * ⟨y, hsL hy⟩ := rfl
    rw [this, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ]
    exact mul_le_one' ihx ihy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_le_one_of_isIntegral (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {T L : Subalgebra k K'}
    (hTL : T ≤ L) (f : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (hT : ∀ y (hy : y ∈ T), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y, hTL hy⟩) ≤ 1)
    (x : K') (hx : x ∈ L) (hint : IsIntegral T x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨x, hx⟩) ≤ 1 := by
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
  rw [not_le] at hlt
  set n := P.natDegree with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [Polynomial.Monic.natDegree_eq_zero hPm] at h0
    rw [h0, Polynomial.eval₂_one] at hfz
    have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ) hfz
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC hξ] at h1
    exact one_ne_zero h1
  · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hn] at hfz
    have hcoef : P.coeff n = 1 := Polynomial.Monic.coeff_natDegree hPm
    rw [hcoef, map_one, one_mul] at hfz
    have hzn : z ^ n = -∑ i ∈ Finset.range n, (f.comp ι) (P.coeff i) * z ^ i :=
      eq_neg_of_add_eq_zero_right hfz
    set r := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ z
    have hr1 : 1 ≤ r := hlt.le
    have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (∑ i ∈ Finset.range n, (f.comp ι) (P.coeff i) * z ^ i) ≤ r ^ (n - 1) := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_sum_le hC hξ
      intro i hi
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ]
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((f.comp ι) (P.coeff i)) ≤ 1 := hT _ (P.coeff i).2
      have h2 : r ^ i ≤ r ^ (n - 1) :=
        pow_le_pow_right₀ hr1 (by have := Finset.mem_range.mp hi; omega)
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((f.comp ι) (P.coeff i)) * r ^ i ≤ 1 * r ^ (n - 1) := mul_le_mul' h1 h2
        _ = r ^ (n - 1) := one_mul _
    have h3 : r ^ n ≤ r ^ (n - 1) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ, hzn, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_neg hC hN hξ]; exact hb
    have h4 : r ^ (n - 1) < r ^ n := pow_lt_pow_right₀ hlt (by omega)
    exact absurd h3 (not_le.mpr h4)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
