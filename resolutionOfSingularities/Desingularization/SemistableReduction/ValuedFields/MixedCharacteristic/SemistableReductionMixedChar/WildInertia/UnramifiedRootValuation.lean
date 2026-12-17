import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.WildInertia
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers

section
variable {M : Type*} [Field M] (v : Valuation M ℝ≥0)

def IsIntegralAtPrime (P : M[X]) : Prop := ∀ j, v (P.coeff j) ≤ 1
def IsSmoothAtPrime (P : M[X]) : Prop := ∀ j, v (P.coeff j) < 1

variable {v}

theorem IsIntegralAtPrime.mul {P Q : M[X]} (hP : IsIntegralAtPrime v P) (hQ : IsIntegralAtPrime v Q) : IsIntegralAtPrime v (P * Q) := fun j => by
  rw [coeff_mul]
  exact Valuation.map_sum_le v fun i _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

theorem IsSmoothAtPrime.mul {P Q : M[X]} (hP : IsSmoothAtPrime v P) (hQ : IsIntegralAtPrime v Q) : IsSmoothAtPrime v (P * Q) := fun j => by
  rw [coeff_mul]
  refine Valuation.map_sum_lt v one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hQ _)) (hP _)

theorem IsSmoothAtPrime.add {P Q : M[X]} (hP : IsSmoothAtPrime v P) (hQ : IsSmoothAtPrime v Q) : IsSmoothAtPrime v (P + Q) := fun j => by
  rw [coeff_add]; exact Valuation.map_add_lt v (hP _) (hQ _)

theorem coeffIntegral_one : IsIntegralAtPrime v (1 : M[X]) := fun j => by
  rw [coeff_one]; split_ifs <;> simp

theorem coeffIntegral_X_sub_C {a : M} (ha : v a ≤ 1) : IsIntegralAtPrime v (X - C a) := fun j => by
  rw [coeff_sub, coeff_X, coeff_C]
  refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [ha]

theorem IsIntegralAtPrime.pow {P : M[X]} (hP : IsIntegralAtPrime v P) (n : ℕ) : IsIntegralAtPrime v (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffIntegral_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem coeffSmall_C {a : M} (ha : v a < 1) : IsSmoothAtPrime v (C a) := fun j => by
  rw [coeff_C]; split_ifs <;> simp [ha]

theorem prod_congr_pow {ι : Type*} (s : Finset ι) (y : ι → M) {a : M} (ha : v a ≤ 1) (hy : ∀ i ∈ s, v (y i - a) < 1) :
    IsSmoothAtPrime v (∏ i ∈ s, (X - C (y i)) - (X - C a) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hyi : v (y i) ≤ 1 := by
      have : y i = (y i - a) + a := by ring
      rw [this]
      exact (v.map_add _ _).trans (max_le (hy i (Finset.mem_insert_self _ _)).le ha)
    have e : (X - C (y i)) * ∏ i ∈ s, (X - C (y i)) - (X - C a) ^ (s.card + 1) =
        (∏ i ∈ s, (X - C (y i)) - (X - C a) ^ s.card) * (X - C (y i)) + C (a - y i) * (X - C a) ^ s.card := by
      rw [C_sub]; ring
    rw [e]
    refine ((ih fun j hj => hy j (Finset.mem_insert_of_mem hj)).mul (coeffIntegral_X_sub_C hyi)).add
      ((coeffSmall_C ?_).mul ((coeffIntegral_X_sub_C ha).pow _))
    rw [Valuation.map_sub_swap]; exact hy i (Finset.mem_insert_self _ _)

theorem coeffIntegral_prod {ι : Type*} (s : Finset ι) (y : ι → M) (hy : ∀ i ∈ s, v (y i) ≤ 1) :
    IsIntegralAtPrime v (∏ i ∈ s, (X - C (y i))) :=
  Finset.prod_induction _ (IsIntegralAtPrime v) (fun _ _ => IsIntegralAtPrime.mul) coeffIntegral_one fun i hi => coeffIntegral_X_sub_C (hy i hi)

theorem valuation_pow_sub_pow {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1) (e : ℕ) {a b : M} (hb : v b ≤ 1) (hab : v (a - b) = 1) :
    v (a ^ p ^ e - b ^ p ^ e) = 1 := by
  have h := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_add_pow_sub_le v hp (a - b) b e (R := 1) hab.le hb
  rw [sub_add_cancel, one_pow, mul_one] at h
  have e1 : a ^ p ^ e - b ^ p ^ e = (a ^ p ^ e - ((a - b) ^ p ^ e + b ^ p ^ e)) + (a - b) ^ p ^ e := by ring
  have h1 : v ((a - b) ^ p ^ e) = 1 := by rw [map_pow, hab, one_pow]
  rw [e1, Valuation.map_add_eq_of_lt_right v (by rw [h1]; exact h.trans_lt hp1), h1]

end

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {v : Valuation M ℝ≥0}

def stabilizer (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x) (x : M) : Subgroup (M ≃ₐ[K] M) where
  carrier := {τ | v (τ x - x) < 1}
  one_mem' := by simp
  mul_mem' := fun {σ τ} hσ hτ => by
    have e : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
      rw [AlgEquiv.mul_apply, map_sub]; ring
    rw [Set.mem_setOf_eq, e]
    exact Valuation.map_add_lt v (by rw [hD]; exact hτ) hσ
  inv_mem' := fun {σ} hσ => by
    have e : v (σ⁻¹ x - x) = v (σ x - x) := by
      rw [← hD σ (σ⁻¹ x - x), map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
        Valuation.map_sub_swap]
    rw [Set.mem_setOf_eq, e]; exact hσ

theorem abs_root_eq_of_residue_degree [Finite (M ≃ₐ[K] M)] {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1)
    (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x) {x : M} (hx : v x ≤ 1) {σ₀ : M ≃ₐ[K] M}
    (h₀ : ¬ v (σ₀ x - x) < 1) :
    ∃ θ : M, v θ ≤ 1 ∧ σ₀ θ ≠ θ ∧ ∀ σ : M ≃ₐ[K] M, σ θ = θ ∨ v (σ θ - θ) = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set T := stabilizer hD x with hT
  haveI : Fintype T := Fintype.ofFinite T
  obtain ⟨e, m, hm, ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Fintype.card_pos (α := T)).ne' p hp.ne_one
  set t := Fintype.card T with htdef
  set q := p ^ e with hq
  have hqt : q ≤ t := by rw [ht]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p))
  let f : (M ≃ₐ[K] M) → M[X] := fun σ => ∏ τ : T, (X - C (σ ((τ : M ≃ₐ[K] M) x)))
  have hfint : ∀ σ, IsIntegralAtPrime v (f σ) := fun σ => coeffIntegral_prod _ _ fun τ _ => by rw [hD, hD]; exact hx
  have hfc : ∀ σ, IsSmoothAtPrime v (f σ - (X - C (σ x)) ^ t) := fun σ => by
    have := prod_congr_pow (v := v) (Finset.univ : Finset T) (fun τ => σ ((τ : M ≃ₐ[K] M) x)) (a := σ x)
      (by rw [hD]; exact hx) (fun τ _ => by rw [← map_sub, hD]; exact τ.2)
    rwa [Finset.card_univ] at this
  set θ := (f 1).coeff (t - q) with hθ
  have hσθ : ∀ σ : M ≃ₐ[K] M, σ θ = (f σ).coeff (t - q) := fun σ => by
    have : (f 1).map (σ : M →+* M) = f σ := by
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgEquiv.one_apply]
      rfl
    rw [← this, coeff_map, hθ]; rfl
  have hcoef : ∀ r : M, ((X - C r) ^ t).coeff (t - q) = (-r) ^ q * (t.choose q : M) := fun r => by
    rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.sub_sub_self hqt, Nat.choose_symm hqt]
  have hch : v (t.choose q : M) = 1 :=
    Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_natCast_eq_one v hp hp1 (by rw [ht]; exact Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.not_dvd_choose e hm)
  have hin : ∀ σ : M ≃ₐ[K] M, σ ∈ T → σ θ = θ := by
    intro σ hσ
    rw [hσθ, hθ]
    apply congrArg (fun P : M[X] => P.coeff (t - q))
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨σ, hσ⟩ : T))
      (fun τ : T => X - C (σ ((τ : M ≃ₐ[K] M) x)))
      (fun τ : T => X - C ((τ : M ≃ₐ[K] M) x)) fun τ => rfl
  have hout : ∀ σ : M ≃ₐ[K] M, σ ∉ T → v (σ θ - θ) = 1 := by
    intro σ hσ
    have h1 : v (σ x - x) = 1 := by
      refine le_antisymm ((Valuation.map_sub v _ _).trans (by rw [hD]; exact max_le hx hx)) (not_lt.1 hσ)
    have h2 : v ((-(σ x)) ^ q - (-x) ^ q) = 1 :=
      valuation_pow_sub_pow hp hp1 e (by rwa [Valuation.map_neg]) (by
        rw [neg_sub_neg, Valuation.map_sub_swap]; exact h1)
    have e1 : σ θ - θ = ((f σ - (X - C (σ x)) ^ t).coeff (t - q) - (f 1 - (X - C ((1 : M ≃ₐ[K] M) x)) ^ t).coeff (t - q)) +
        ((-(σ x)) ^ q - (-x) ^ q) * (t.choose q : M) := by
      rw [hσθ, hθ, coeff_sub, coeff_sub, hcoef, hcoef, AlgEquiv.one_apply]; ring
    have h3 : v (((-(σ x)) ^ q - (-x) ^ q) * (t.choose q : M)) = 1 := by rw [map_mul, h2, hch, one_mul]
    rw [e1, Valuation.map_add_eq_of_lt_right v (by rw [h3]; exact Valuation.map_sub_lt v (hfc σ _) (hfc 1 _)), h3]
  refine ⟨θ, hfint 1 _, ?_, fun σ => ?_⟩
  · intro h
    have := hout σ₀ h₀
    rw [h, sub_self, map_zero] at this
    exact zero_ne_one this
  · by_cases hσ : σ ∈ T
    · exact Or.inl (hin σ hσ)
    · exact Or.inr (hout σ hσ)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
