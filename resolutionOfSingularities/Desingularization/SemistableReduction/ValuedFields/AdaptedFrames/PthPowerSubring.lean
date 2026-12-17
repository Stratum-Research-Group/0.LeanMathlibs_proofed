import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap

section
variable {R : Type u} [CommRing R] {p : ℕ}

def signedSum {s : ℕ} (z : Fin s → R) (I : Fin s → Fin p) : R := ∏ i, z i ^ (I i : ℕ)

def MemSpan (p : ℕ) {s : ℕ} (z : Fin s → R) (A : Set R) (y : R) : Prop :=
  ∃ c : (Fin s → Fin p) → R, (∀ I, c I ∈ A) ∧ y = ∑ I, signedSum z I * c I ^ p

variable [hp : Fact p.Prime] [CharP R p]

lemma inseparableMap_zero {s : ℕ} (z : Fin s → R) (A : Subring R) : MemSpan p z A 0 :=
  ⟨fun _ => 0, fun _ => A.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma inseparableMap_add {s : ℕ} {z : Fin s → R} {A : Subring R} {y y' : R} (h : MemSpan p z A y)
    (h' : MemSpan p z A y') : MemSpan p z A (y + y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨fun I => c I + c' I, fun I => A.add_mem (hc I) (hc' I), ?_⟩
  simp only [add_pow_char, mul_add, Finset.sum_add_distrib]

lemma inseparableMap_sum {s : ℕ} {z : Fin s → R} {A : Subring R} {ι : Type*} (t : Finset ι) (f : ι → R)
    (h : ∀ i ∈ t, MemSpan p z A (f i)) : MemSpan p z A (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using inseparableMap_zero (p := p) z A
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact inseparableMap_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma inseparableMap_mul_pow {s : ℕ} {z : Fin s → R} {A : Subring R} {y b : R} (h : MemSpan p z A y)
    (hb : b ∈ A) : MemSpan p z A (y * b ^ p) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => c I * b, fun I => A.mul_mem (hc I) hb, ?_⟩
  simp only [Finset.sum_mul, mul_pow, mul_assoc]

lemma inseparableMap_single {s : ℕ} (z : Fin s → R) {A : Subring R} (I : Fin s → Fin p) {b : R}
    (hb : b ∈ A) : MemSpan p z A (signedSum z I * b ^ p) := by
  classical
  refine ⟨fun J => if J = I then b else 0,
    fun J => by dsimp only; split_ifs <;> simp [hb, A.zero_mem], ?_⟩
  simp [ite_pow, zero_pow hp.out.ne_zero]

lemma inseparableMap_neg {s : ℕ} {z : Fin s → R} {A : Subring R} {y : R} (h : MemSpan p z A y) :
    MemSpan p z A (-y) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => -c I, fun I => A.neg_mem (hc I), ?_⟩
  have h1 : ∀ x : R, (-x) ^ p = -(x ^ p) := fun x => by
    rw [neg_pow, neg_one_pow_char R p]; ring
  simp only [h1, mul_neg, Finset.sum_neg_distrib]

lemma pMonomial_zero {s : ℕ} (z : Fin s → R) : signedSum z (0 : Fin s → Fin p) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp [signedSum]

lemma pMonomial_mul {s : ℕ} (z : Fin s → R) (I J : Fin s → Fin p) :
    signedSum z I * signedSum z J = signedSum z (fun i => (⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
      (∏ i, z i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  unfold signedSum
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]

lemma inseparableMap_mul {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {y y' : R}
    (h : MemSpan p z A y) (h' : MemSpan p z A y') : MemSpan p z A (y * y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  rw [Finset.sum_mul_sum]
  refine inseparableMap_sum _ _ fun I _ => inseparableMap_sum _ _ fun J _ => ?_
  have e : signedSum z I * c I ^ p * (signedSum z J * c' J ^ p) = signedSum z I * signedSum z J * (c I * c' J) ^ p := by ring
  rw [e, pMonomial_mul, mul_assoc, ← mul_pow]
  exact inseparableMap_single z _ (A.mul_mem (A.prod_mem fun i _ => A.pow_mem (hz i) _)
    (A.mul_mem (hc I) (hc' J)))

lemma inseparableMap_one {s : ℕ} (z : Fin s → R) (A : Subring R) : MemSpan p z A 1 := by
  have := inseparableMap_single (p := p) z (A := A) 0 A.one_mem
  rwa [pMonomial_zero, one_pow, mul_one] at this

def springMap (p : ℕ) [Fact p.Prime] [CharP R p] {s : ℕ} (z : Fin s → R) (A : Subring R)
    (hz : ∀ i, z i ∈ A) : Subring R where
  carrier := {y | MemSpan p z A y}
  mul_mem' := inseparableMap_mul hz
  one_mem' := inseparableMap_one z A
  add_mem' := inseparableMap_add
  zero_mem' := inseparableMap_zero z A
  neg_mem' := inseparableMap_neg

lemma pow_mem_pthPowerSubring {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {b : R}
    (hb : b ∈ A) : b ^ p ∈ springMap p z A hz := by
  have := inseparableMap_single (p := p) z (A := A) 0 hb
  rwa [pMonomial_zero, one_mul] at this

lemma generator_mem_pthPowerSubring {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) (i : Fin s) :
    z i ∈ springMap p z A hz := by
  classical
  have h := inseparableMap_single (p := p) z (A := A) (Function.update 0 i ⟨1, hp.out.one_lt⟩) A.one_mem
  have e : signedSum z (Function.update (0 : Fin s → Fin p) i ⟨1, hp.out.one_lt⟩) = z i := by
    unfold signedSum
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb; simp [Function.update_of_ne hb]
    · simp
  rwa [e, one_pow, mul_one] at h

lemma pthPowerSubring_le {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {y : R}
    (h : MemSpan p z A y) : y ∈ A := by
  obtain ⟨c, hc, rfl⟩ := h
  exact A.sum_mem fun I _ => A.mul_mem (A.prod_mem fun i _ => A.pow_mem (hz i) _)
    (A.pow_mem (hc I) _)

lemma inseparableMap_trans {s t : ℕ} {z : Fin s → R} {w : Fin t → R} {A : Subring R} (hz : ∀ i, z i ∈ A)
    (hw : ∀ i, w i ∈ springMap p z A hz) {y : R} (h : MemSpan p w A y) : MemSpan p z A y := by
  obtain ⟨c, hc, rfl⟩ := h
  exact (springMap p z A hz).sum_mem fun I _ => (springMap p z A hz).mul_mem
    ((springMap p z A hz).prod_mem fun i _ => (springMap p z A hz).pow_mem (hw i) _)
    (pow_mem_pthPowerSubring hz (hc I))

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap
