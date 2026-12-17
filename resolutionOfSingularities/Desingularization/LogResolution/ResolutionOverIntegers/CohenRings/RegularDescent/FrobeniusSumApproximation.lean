import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusSumApproximation

section

variable {A : Type*} [CommRing A]

theorem dvd_of_sum_pow_mul_pow_eq_zero [IsDomain A] (p : ℕ) {ι : Type*} [Fintype ι] (x : A) (hx : x ≠ 0) (w : ι → A)
    (hmod : ∀ d : ι → A, x ∣ ∑ i, d i ^ p * w i → ∀ i, x ∣ d i)
    (c : ι → Fin p → A) (hc : ∑ i, ∑ j : Fin p, c i j ^ p * w i * x ^ (j : ℕ) = 0) :
    ∀ i j, x ∣ c i j := by
  classical
  suffices H : ∀ n (hn : n < p), ∀ i, x ∣ c i ⟨n, hn⟩ by
    intro i j; exact H j.1 j.2 i
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro hn
  set S := ∑ i, c i ⟨n, hn⟩ ^ p * w i with hS
  have hdiff : x ^ (n + 1) ∣ (∑ i, ∑ j : Fin p, c i j ^ p * w i * x ^ (j : ℕ)) - x ^ n * S := by
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin p))]
    have : c i ⟨n, hn⟩ ^ p * w i * x ^ n - x ^ n * (c i ⟨n, hn⟩ ^ p * w i) = 0 := by ring
    rw [add_sub_right_comm, this, zero_add]
    refine Finset.dvd_sum fun j hj => ?_
    have hjn : j ≠ ⟨n, hn⟩ := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne (fun h : (j : ℕ) = n => hjn (Fin.ext h)) with hlt | hgt
    · obtain ⟨d, hd⟩ := IH j hlt j.2 i
      have hj' : (⟨(j : ℕ), j.2⟩ : Fin p) = j := rfl
      rw [hj'] at hd
      rw [hd, mul_pow]
      have : x ^ (n + 1) ∣ x ^ p * x ^ (j : ℕ) := by
        rw [← pow_add]; exact pow_dvd_pow x (by omega)
      exact this.trans ⟨d ^ p * w i, by ring⟩
    · exact (pow_dvd_pow x (by omega : n + 1 ≤ (j : ℕ))).trans (dvd_mul_left _ _)
  rw [hc, zero_sub] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hxn : x ^ n ≠ 0 := pow_ne_zero _ hx
  have hS' : S = -(x * r) := by
    have : x ^ n * (S + x * r) = 0 := by linear_combination -hr
    have := (mul_eq_zero.mp this).resolve_left hxn
    exact eq_neg_of_add_eq_zero_left this
  have hxS : x ∣ S := ⟨-r, by rw [hS']; ring⟩
  exact fun i => hmod (fun i => c i ⟨n, hn⟩) hxS i

theorem eq_zero_of_sum_pow_mul_pow_eq_zero [IsDomain A] (p : ℕ) {ι : Type*} [Fintype ι] (x : A) (hx : x ≠ 0) (w : ι → A)
    (hmod : ∀ d : ι → A, x ∣ ∑ i, d i ^ p * w i → ∀ i, x ∣ d i)
    (hsep : ∀ y : A, (∀ k : ℕ, x ^ k ∣ y) → y = 0)
    (c : ι → Fin p → A) (hc : ∑ i, ∑ j : Fin p, c i j ^ p * w i * x ^ (j : ℕ) = 0) : c = 0 := by
  have key : ∀ k : ℕ, ∀ c : ι → Fin p → A, (∑ i, ∑ j : Fin p, c i j ^ p * w i * x ^ (j : ℕ) = 0) →
      ∀ i j, x ^ k ∣ c i j := by
    intro k
    induction k with
    | zero => intro c _ i j; simp
    | succ k IH =>
      intro c hc i j
      have hd := dvd_of_sum_pow_mul_pow_eq_zero p x hx w hmod c hc
      choose c' hc' using hd
      have hsum : ∑ i, ∑ j : Fin p, c' i j ^ p * w i * x ^ (j : ℕ) = 0 := by
        have h1 : ∑ i, ∑ j : Fin p, c i j ^ p * w i * x ^ (j : ℕ)
            = x ^ p * ∑ i, ∑ j : Fin p, c' i j ^ p * w i * x ^ (j : ℕ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc' i j, mul_pow]; ring
        rw [hc] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hx)
      obtain ⟨d, hd⟩ := IH c' hsum i j
      exact ⟨d, by rw [hc' i j, hd, pow_succ]; ring⟩
  funext i j
  exact hsep _ fun k => key k c hc i j

end

section

variable {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] {ι : Type*} [Fintype ι]

def frobeniusSum (w : ι → A) : (ι → A) →+ A where
  toFun c := ∑ i, c i ^ p * w i
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_add' c d := by simp only [Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib]

theorem frobeniusSum_apply (w : ι → A) (c : ι → A) : frobeniusSum p w c = ∑ i, c i ^ p * w i := rfl

theorem frobeniusSum_single [DecidableEq ι] (w : ι → A) (i0 : ι) (v : A) :
    frobeniusSum p w (Pi.single i0 v) = v ^ p * w i0 := by
  rw [frobeniusSum_apply, Finset.sum_eq_single i0]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

theorem frobeniusSum_const_mul (w : ι → A) (u : A) (c : ι → A) :
    frobeniusSum p w (fun i => u * c i) = u ^ p * frobeniusSum p w c := by
  rw [frobeniusSum_apply, frobeniusSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, mul_assoc]

end

section

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]

noncomputable def approxSeq (F : (ι → A) →+ A) (J : ℕ → Ideal A) (n : Ideal A) (hJ0 : J 0 = ⊤)
    (hstep : ∀ k z, z ∈ J k → ∃ c : ι → A, (∀ i, c i ∈ n ^ k) ∧ z - F c ∈ J (k + 1)) (y : A) :
    (k : ℕ) → {C : ι → A // y - F C ∈ J k}
  | 0 => ⟨0, by rw [hJ0]; exact Submodule.mem_top⟩
  | k + 1 => ⟨(approxSeq F J n hJ0 hstep y k).1 + Classical.choose (hstep k _ (approxSeq F J n hJ0 hstep y k).2), by
      have h := (Classical.choose_spec (hstep k _ (approxSeq F J n hJ0 hstep y k).2)).2
      rw [map_add, ← sub_sub]; exact h⟩

theorem approxSeq_succ_sub_mem_pow (F : (ι → A) →+ A) (J : ℕ → Ideal A) (n : Ideal A) (hJ0 : J 0 = ⊤)
    (hstep : ∀ k z, z ∈ J k → ∃ c : ι → A, (∀ i, c i ∈ n ^ k) ∧ z - F c ∈ J (k + 1)) (y : A) (k : ℕ) (i : ι) :
    (approxSeq F J n hJ0 hstep y (k + 1)).1 i - (approxSeq F J n hJ0 hstep y k).1 i ∈ n ^ k := by
  simp only [approxSeq, Pi.add_apply, add_sub_cancel_left]
  exact (Classical.choose_spec (hstep k _ (approxSeq F J n hJ0 hstep y k).2)).1 i

theorem surjective_of_approx_step (F : (ι → A) →+ A) (n : Ideal A) (J : ℕ → Ideal A)
    (hJ0 : J 0 = ⊤) (hJn : ∀ k, J k ≤ n ^ k)
    (hF : ∀ k (c : ι → A), (∀ i, c i ∈ n ^ k) → F c ∈ n ^ k)
    (hstep : ∀ k z, z ∈ J k → ∃ c : ι → A, (∀ i, c i ∈ n ^ k) ∧ z - F c ∈ J (k + 1))
    (hpre : ∀ f : ℕ → A, (∀ k, f (k + 1) - f k ∈ n ^ k) → ∃ L, ∀ k, f k - L ∈ n ^ k)
    (hsep : ∀ y : A, (∀ k, y ∈ n ^ k) → y = 0) : Function.Surjective F := by
  intro y
  have hL : ∀ i, ∃ L, ∀ k, (approxSeq F J n hJ0 hstep y k).1 i - L ∈ n ^ k := fun i =>
    hpre (fun k => (approxSeq F J n hJ0 hstep y k).1 i) (fun k => approxSeq_succ_sub_mem_pow F J n hJ0 hstep y k i)
  choose L hL using hL
  refine ⟨L, ?_⟩
  have h0 : y - F L = 0 := hsep _ fun k => by
    have h1 := hJn k (approxSeq F J n hJ0 hstep y k).2
    have h2 : F ((approxSeq F J n hJ0 hstep y k).1 - L) ∈ n ^ k := hF k _ fun i => hL i k
    have : y - F L = (y - F (approxSeq F J n hJ0 hstep y k).1) + F ((approxSeq F J n hJ0 hstep y k).1 - L) := by
      rw [map_sub]; ring
    rw [this]; exact add_mem h1 h2
  exact (sub_eq_zero.mp h0).symm

theorem exists_sub_mem_map_pow_of_isPrecomplete {R : Type*} [CommRing R] (𝔪 I : Ideal R) (hc : IsPrecomplete 𝔪 R) (f : ℕ → R ⧸ I)
    (hf : ∀ k, f (k + 1) - f k ∈ (𝔪 ^ k).map (Ideal.Quotient.mk I)) :
    ∃ L, ∀ k, f k - L ∈ (𝔪 ^ k).map (Ideal.Quotient.mk I) := by
  have hδ : ∀ k, ∃ d ∈ 𝔪 ^ k, Ideal.Quotient.mk I d = f (k + 1) - f k := fun k =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hf k)
  choose δ hδm hδe using hδ
  obtain ⟨f0, hf0⟩ := Ideal.Quotient.mk_surjective (f 0)
  let g : ℕ → R := fun k => f0 + ∑ i ∈ Finset.range k, δ i
  have hg : ∀ k, Ideal.Quotient.mk I (g k) = f k := by
    intro k
    induction k with
    | zero => simp [g, hf0]
    | succ k ih =>
      have : g (k + 1) = g k + δ k := by simp only [g, Finset.sum_range_succ, add_assoc]
      rw [this, map_add, ih, hδe, add_sub_cancel]
  obtain ⟨L', hL'⟩ := hc.prec (f := g) (fun {a b} hab => by
    rw [SModEq.sub_mem]
    have hs : g a - g b = -∑ i ∈ Finset.Ico a b, δ i := by
      rw [Finset.sum_Ico_eq_sub _ hab]; simp only [g]; ring
    have : g a - g b ∈ 𝔪 ^ a := by
      rw [hs]
      exact neg_mem (Submodule.sum_mem _ fun i hi =>
        Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1 (hδm i))
    simpa using this)
  refine ⟨Ideal.Quotient.mk I L', fun k => ?_⟩
  rw [← hg k, ← map_sub]
  refine Ideal.mem_map_of_mem _ ?_
  have := SModEq.sub_mem.mp (hL' k)
  simpa using this

end

end FrobeniusSumApproximation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
