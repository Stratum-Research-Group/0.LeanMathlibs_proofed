import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.SmoothModelExistence
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorCount
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem coeff_prod_le (S : Multiset Ω) :
    ∀ i, w ((S.map fun τ => (X - C τ : Polynomial Ω)).prod.coeff i) ≤ (S.map fun τ => max 1 (w τ)).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    intro i
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons τ S ih =>
    intro i
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    set F := (S.map fun τ => (X - C τ : Polynomial Ω)).prod
    set B := (S.map fun τ => max 1 (w τ)).prod
    have h2 : w (τ * F.coeff i) ≤ max 1 (w τ) * B := by
      rw [map_mul]; exact mul_le_mul' (le_max_right _ _) (ih i)
    have h1 : ∀ n, w (F.coeff n) ≤ max 1 (w τ) * B := fun n =>
      (ih n).trans (le_mul_of_one_le_left zero_le (le_max_left _ _))
    cases i with
    | zero =>
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, Valuation.map_neg]; exact h2
    | succ n =>
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      exact (w.map_sub _ _).trans (max_le (h1 n) h2)

theorem factor_le {T τ : Ω} {κ : ℝ≥0} {q : ℕ} (hT : w T ≤ 1) (hκ : κ ≤ 1) (h : κ ≤ w (T - τ) ^ q) :
    max 1 (w τ) ^ q * κ ≤ w (T - τ) ^ q := by
  rcases le_or_gt (w τ) 1 with h1 | h1
  · rw [max_eq_left h1, one_pow, one_mul]; exact h
  · rw [max_eq_right h1.le]
    have : w (T - τ) = w τ := by
      rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left _ (hT.trans_lt h1)
    rw [this]; exact mul_le_of_le_one_right zero_le hκ

theorem prod_factor_le {T : Ω} {κ : ℝ≥0} {q : ℕ} (hT : w T ≤ 1) (hκ : κ ≤ 1) (S : Multiset Ω) :
    (∀ τ ∈ S, κ ≤ w (T - τ) ^ q) →
    (S.map fun τ => max 1 (w τ)).prod ^ q * κ ^ Multiset.card S ≤ (S.map fun τ => w (T - τ)).prod ^ q := by
  induction S using Multiset.induction_on with
  | empty => intro _; simp
  | cons τ S ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_pow, mul_pow,
      pow_succ]
    have h1 := factor_le w hT hκ (h τ (Multiset.mem_cons_self _ _))
    have h2 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    calc max 1 (w τ) ^ q * (S.map fun τ => max 1 (w τ)).prod ^ q * (κ ^ Multiset.card S * κ)
        = (max 1 (w τ) ^ q * κ) * ((S.map fun τ => max 1 (w τ)).prod ^ q * κ ^ Multiset.card S) := by ring
      _ ≤ w (T - τ) ^ q * (S.map fun τ => w (T - τ)).prod ^ q := mul_le_mul' h1 h2

theorem gaussNorm_le [IsAlgClosed Ω] {T : Ω} {κ : ℝ≥0} {q : ℕ} (hT : w T ≤ 1) (hκ : κ ≤ 1) (P : Polynomial Ω)
    (hdeg : P.natDegree < q) (hroot : ∀ τ, P.eval τ = 0 → κ ≤ w (T - τ) ^ q) (hP : P ≠ 0) :
    ∀ i, w (P.coeff i) * κ ≤ w (P.eval T) := by
  intro i
  have hs : P.Splits := IsAlgClosed.splits P
  have hq : q ≠ 0 := by omega
  have hfac := hs.eq_prod_roots
  set S := P.roots with hS
  have hcard : Multiset.card S = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hS' : ∀ τ ∈ S, κ ≤ w (T - τ) ^ q := fun τ hτ => hroot τ ((mem_roots hP).1 hτ)
  have h1 := prod_factor_le w hT hκ S hS'
  set B := (S.map fun τ => max 1 (w τ)).prod
  set Y := (S.map fun τ => w (T - τ)).prod
  have h2 : B * κ ≤ Y := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le hq).1 ?_
    rw [mul_pow]
    refine le_trans ?_ h1
    have hle : Multiset.card S ≤ q := by rw [hcard]; exact hdeg.le
    exact mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le hκ hle)
  have hev : w (P.eval T) = w P.leadingCoeff * Y := by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C, map_mul, eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro x _
    simp
  have hco : w (P.coeff i) ≤ w P.leadingCoeff * B := by
    conv_lhs => rw [hfac]
    rw [coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (coeff_prod_le w S i)
  calc w (P.coeff i) * κ ≤ w P.leadingCoeff * B * κ := by gcongr
    _ = w P.leadingCoeff * (B * κ) := mul_assoc _ _ _
    _ ≤ w P.leadingCoeff * Y := by gcongr
    _ = w (P.eval T) := hev.symm

theorem factor_product_bound {p : ℕ} (hp : p.Prime) {T a : Ω} {j : ℕ} {s σ : ℝ≥0} (hj : 0 < j) (hT : w T ≤ 1)
    (hσ : σ = w (T ^ p ^ j - a)) (hs : s ^ p ^ j = σ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hpσ : w (p : Ω) ≤ σ ^ 2) :
    HighestTerm w s ((taylor T (X ^ p ^ j - C a : Polynomial Ω) : Polynomial Ω) : PowerSeries Ω) (p ^ j) σ := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hs1 : s ≤ 1 := by
    by_contra h
    exact absurd (hs ▸ hσ1) (not_le.2 (one_lt_pow₀ (not_le.1 h) hq.ne'))
  have hco : ∀ i, (taylor T (X ^ p ^ j - C a : Polynomial Ω)).coeff i =
      T ^ (p ^ j - i) * ((p ^ j).choose i : Ω) - (C a : Polynomial Ω).coeff i := by
    intro i
    rw [map_sub, taylor_C, taylor_apply, pow_comp, X_comp, coeff_sub, coeff_X_add_C_pow]
  have hpσ' : w (p : Ω) ≤ σ := hpσ.trans (by rw [pow_two]; exact mul_le_of_le_one_left zero_le hσ1)
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_coe, hco, coeff_C, if_neg hq.ne', Nat.sub_self, Nat.choose_self]
    simp [hs]
  · intro i
    rw [Polynomial.coeff_coe, hco]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hσ]
    rw [coeff_C, if_neg hi.ne', sub_zero, map_mul, map_pow]
    rcases lt_trichotomy i (p ^ j) with h | h | h
    · have hdvd : p ∣ (p ^ j).choose i := hp.dvd_choose_pow hi.ne' h.ne
      calc w T ^ (p ^ j - i) * w (((p ^ j).choose i : ℕ) : Ω) * s ^ i ≤ 1 * w (p : Ω) * 1 := by
            gcongr
            · exact pow_le_one₀ zero_le hT
            · exact valuation_natCast_le_residueChar w hdvd
            · exact pow_le_one₀ zero_le hs1
        _ ≤ σ := by simpa using hpσ'
    · rw [h, Nat.sub_self, Nat.choose_self]; simp [hs]
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  · intro i hi
    rw [Polynomial.coeff_coe, hco, coeff_C, if_neg (by omega), Nat.choose_eq_zero_of_lt hi]
    simpa using hσ0

theorem count_taylor_coeff_le (ψ : Polynomial Ω) {T b : Ω} {s σ : ℝ≥0} {q : ℕ} (hs : w (T - b) ≤ s)
    (hsq : s ^ q = σ) :
    count (taylor b ψ) (fun τ => w τ ≤ s) ≤ count ψ (fun τ => w (T - τ) ^ q ≤ σ) := by
  classical
  have hr : (taylor b ψ).roots.map (fun x => 1 * x + b) = ψ.roots := by
    have := map_roots_comp_C_mul_X_add_C ψ 1 b isUnit_one
    rwa [map_one, one_mul, ← taylor_apply] at this
  unfold count
  rw [← hr, Multiset.filter_map, Multiset.card_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)
  intro Y hY
  simp only [Function.comp, one_mul]
  rw [← hsq]
  have h1 : T - (Y + b) = (T - b) - Y := by ring
  rw [h1]
  have h2 : w ((T - b) - Y) ≤ s := le_trans (w.map_sub _ _) (max_le hs hY)
  exact pow_le_pow_left₀ zero_le h2 q

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
