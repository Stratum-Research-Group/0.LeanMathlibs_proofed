import Desingularization.LogResolution.AdditivePolynomials.ResiduePBasis
universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {R : Type u} [CommRing R] {j : ℕ}

def coordMonomial (t : Fin j → R) (I : Fin j → ℕ) : R := ∏ m, t m ^ I m

structure IsDerivationSystem (𝔞 : AddSubgroup R) (t : Fin j → R) (D : Fin j → R →+ R) (p : ℕ) : Prop where
  leib : ∀ i a b, D i (a * b) = a * D i b + b * D i a
  dt : ∀ i l, D i (t l) = if i = l then 1 else 0
  da : ∀ i x, x ∈ 𝔞 → D i x ∈ 𝔞
  ta : ∀ l x, x ∈ 𝔞 → t l * x ∈ 𝔞
  nn : ∀ n : ℕ, 0 < n → n < p → ∀ x, (n : R) * x ∈ 𝔞 → x ∈ 𝔞

variable {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R} {p : ℕ}

lemma IsDerivationSystem.map_one (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) : D i 1 = 0 := by
  have := h.leib i 1 1
  simp only [one_mul, mul_one] at this
  have h2 : D i 1 + D i 1 = D i 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

lemma IsDerivationSystem.map_natCast (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (n : ℕ) : D i (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, h.map_one, add_zero]

lemma IsDerivationSystem.map_pow_succ (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (x : R) (n : ℕ) :
    D i (x ^ (n + 1)) = ((n + 1 : ℕ) : R) * x ^ n * D i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h.leib, ih]
    push_cast; ring

lemma IsDerivationSystem.apply_prod_eq_zero (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ m ∈ s, D i (f m) = 0) : D i (∏ m ∈ s, f m) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.leib, hf a (Finset.mem_insert_self a s),
      ih fun m hm => hf m (Finset.mem_insert_of_mem hm)]
    ring

lemma IsDerivationSystem.apply_pow_coord_eq_zero_of_ne (h : IsDerivationSystem 𝔞 t D p) {i l : Fin j} (hil : i ≠ l) (k : ℕ) : D i (t l ^ k) = 0 := by
  cases k with
  | zero => simp [h.map_one]
  | succ k => rw [h.map_pow_succ, h.dt, if_neg hil, mul_zero]

lemma IsDerivationSystem.map_coordMonomial (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (I : Fin j → ℕ) :
    D i (coordMonomial t I) = (I i : R) * coordMonomial t (Function.update I i (I i - 1)) := by
  classical
  unfold coordMonomial
  rw [← Finset.mul_prod_erase Finset.univ (fun m => t m ^ I m) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun m => t m ^ (Function.update I i (I i - 1)) m)
      (Finset.mem_univ i)]
  have hQ : ∏ m ∈ Finset.univ.erase i, t m ^ (Function.update I i (I i - 1)) m =
      ∏ m ∈ Finset.univ.erase i, t m ^ I m :=
    Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hD : D i (∏ m ∈ Finset.univ.erase i, t m ^ I m) = 0 :=
    h.apply_prod_eq_zero i _ _ fun m hm => h.apply_pow_coord_eq_zero_of_ne (Ne.symm (Finset.ne_of_mem_erase hm)) _
  rw [hQ, h.leib, hD, Function.update_self]
  rcases Nat.eq_zero_or_pos (I i) with h0 | hpos
  · rw [h0]; simp [h.map_one]
  · obtain ⟨k, hk⟩ : ∃ k, I i = k + 1 := ⟨I i - 1, by omega⟩
    rw [hk, h.map_pow_succ, h.dt, if_pos rfl, Nat.add_sub_cancel]
    ring

lemma IsDerivationSystem.pow_coord_mul_mem (h : IsDerivationSystem 𝔞 t D p) (l : Fin j) (k : ℕ) {x : R} (hx : x ∈ 𝔞) : t l ^ k * x ∈ 𝔞 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, mul_comm (t l ^ k), mul_assoc]; exact h.ta l _ ih

lemma IsDerivationSystem.coordMonomial_mul_mem (h : IsDerivationSystem 𝔞 t D p) (I : Fin j → ℕ) {x : R} (hx : x ∈ 𝔞) : coordMonomial t I * x ∈ 𝔞 := by
  classical
  unfold coordMonomial
  have : ∀ s : Finset (Fin j), (∏ m ∈ s, t m ^ I m) * x ∈ 𝔞 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih => rw [Finset.prod_insert ha, mul_assoc]; exact h.pow_coord_mul_mem a _ ih
  exact this _

lemma coordMonomial_zero (t : Fin j → R) : coordMonomial t 0 = 1 := by simp [coordMonomial]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
