import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialBasis
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

section
variable {R : Type u} [CommRing R] {j : ℕ}

def monomialFactor (t : Fin j → R) (I : Fin j → ℕ) : R := ∏ m, t m ^ I m

structure IsValuedDerivation (𝔞 : AddSubgroup R) (t : Fin j → R) (D : Fin j → R →+ R) (p : ℕ) : Prop where
  leib : ∀ i a b, D i (a * b) = a * D i b + b * D i a
  dt : ∀ i l, D i (t l) = if i = l then 1 else 0
  da : ∀ i x, x ∈ 𝔞 → D i x ∈ 𝔞
  ta : ∀ l x, x ∈ 𝔞 → t l * x ∈ 𝔞
  nn : ∀ n : ℕ, 0 < n → n < p → ∀ x, (n : R) * x ∈ 𝔞 → x ∈ 𝔞

variable {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R} {p : ℕ}

lemma IsValuedDerivation.apply_one (h : IsValuedDerivation 𝔞 t D p) (i : Fin j) : D i 1 = 0 := by
  have h1 := h.leib i 1 1
  simp only [one_mul, mul_one] at h1
  have h2 : D i 1 + D i 1 = D i 1 + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel h2

lemma IsValuedDerivation.apply_natCast (h : IsValuedDerivation 𝔞 t D p) (i : Fin j) (n : ℕ) : D i (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, h.apply_one, add_zero]

lemma IsValuedDerivation.apply_pow (h : IsValuedDerivation 𝔞 t D p) (i : Fin j) (x : R) (n : ℕ) :
    D i (x ^ (n + 1)) = ((n + 1 : ℕ) : R) * x ^ n * D i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h.leib, ih]
    push_cast
    ring

lemma IsValuedDerivation.apply_prod_eq_zero (h : IsValuedDerivation 𝔞 t D p) (i : Fin j) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ m ∈ s, D i (f m) = 0) : D i (∏ m ∈ s, f m) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.apply_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.leib, hf a (Finset.mem_insert_self a s),
      ih fun m hm => hf m (Finset.mem_insert_of_mem hm)]
    ring

lemma IsValuedDerivation.apply_pow_var (h : IsValuedDerivation 𝔞 t D p) {i l : Fin j} (hil : i ≠ l) (k : ℕ) : D i (t l ^ k) = 0 := by
  cases k with
  | zero => simp [h.apply_one]
  | succ k => rw [h.apply_pow, h.dt, if_neg hil, mul_zero]

lemma IsValuedDerivation.apply_monomial (h : IsValuedDerivation 𝔞 t D p) (i : Fin j) (I : Fin j → ℕ) :
    D i (monomialFactor t I) = (I i : R) * monomialFactor t (Function.update I i (I i - 1)) := by
  classical
  unfold monomialFactor
  rw [← Finset.mul_prod_erase Finset.univ (fun m => t m ^ I m) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun m => t m ^ (Function.update I i (I i - 1)) m)
      (Finset.mem_univ i)]
  have hQ : ∏ m ∈ Finset.univ.erase i, t m ^ (Function.update I i (I i - 1)) m =
      ∏ m ∈ Finset.univ.erase i, t m ^ I m :=
    Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hD : D i (∏ m ∈ Finset.univ.erase i, t m ^ I m) = 0 :=
    h.apply_prod_eq_zero i _ _ fun m hm => h.apply_pow_var (Ne.symm (Finset.ne_of_mem_erase hm)) _
  rw [hQ, h.leib, hD, Function.update_self]
  rcases Nat.eq_zero_or_pos (I i) with h0 | hpos
  · rw [h0]; simp [h.apply_one]
  · obtain ⟨k, hk⟩ : ∃ k, I i = k + 1 := ⟨I i - 1, by omega⟩
    rw [hk, h.apply_pow, h.dt, if_pos rfl, Nat.add_sub_cancel]
    ring

lemma IsValuedDerivation.pow_var_mem (h : IsValuedDerivation 𝔞 t D p) (l : Fin j) (k : ℕ) {x : R} (hx : x ∈ 𝔞) : t l ^ k * x ∈ 𝔞 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, mul_comm (t l ^ k), mul_assoc]; exact h.ta l _ ih

lemma IsValuedDerivation.monomial_mem (h : IsValuedDerivation 𝔞 t D p) (I : Fin j → ℕ) {x : R} (hx : x ∈ 𝔞) : monomialFactor t I * x ∈ 𝔞 := by
  classical
  unfold monomialFactor
  have key : ∀ s : Finset (Fin j), (∏ m ∈ s, t m ^ I m) * x ∈ 𝔞 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih => rw [Finset.prod_insert ha, mul_assoc]; exact h.pow_var_mem a _ ih
  exact key _

lemma monomial_apply_zero (t : Fin j → R) : monomialFactor t 0 = 1 := by simp [monomialFactor]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
