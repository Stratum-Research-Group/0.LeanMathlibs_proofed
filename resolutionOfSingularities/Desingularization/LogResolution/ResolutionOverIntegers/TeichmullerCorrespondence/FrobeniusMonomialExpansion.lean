import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion
universe v

variable {B : Type v} [CommRing B] {n : ℕ}

def IsFrobeniusMonomialExpansion (p s : ℕ) (t : Fin n → B) (c : B) : Prop :=
  ∃ x : (Fin n → Fin (p ^ s)) → B, c = ∑ a, x a ^ (p ^ s) * ∏ i, t i ^ (a i : ℕ)

variable (p : ℕ) [hp : Fact p.Prime] [CharP B p] (t : Fin n → B)

theorem isFrobeniusMonomialExpansion_add (s : ℕ) {c d : B} (hc : IsFrobeniusMonomialExpansion p s t c) (hd : IsFrobeniusMonomialExpansion p s t d) : IsFrobeniusMonomialExpansion p s t (c + d) := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, rfl⟩ := hd
  refine ⟨x + y, ?_⟩
  simp only [Pi.add_apply, add_pow_char_pow, add_mul, Finset.sum_add_distrib]

theorem isFrobeniusMonomialExpansion_zero (s : ℕ) : IsFrobeniusMonomialExpansion p s t 0 :=
  ⟨0, by simp [zero_pow (pow_ne_zero s hp.out.ne_zero)]⟩

theorem isFrobeniusMonomialExpansion_sum (s : ℕ) {ι : Type*} (F : Finset ι) (f : ι → B) (h : ∀ i ∈ F, IsFrobeniusMonomialExpansion p s t (f i)) :
    IsFrobeniusMonomialExpansion p s t (∑ i ∈ F, f i) :=
  Finset.sum_induction f (IsFrobeniusMonomialExpansion p s t) (fun _ _ => isFrobeniusMonomialExpansion_add p t s) (isFrobeniusMonomialExpansion_zero p t s) h

theorem isFrobeniusMonomialExpansion_pow_mul_prod (s : ℕ) (y : B) (e : Fin n → ℕ) : IsFrobeniusMonomialExpansion p s t (y ^ (p ^ s) * ∏ i, t i ^ e i) := by
  classical
  have hq : 0 < p ^ s := pow_pos hp.out.pos s
  let a : Fin n → Fin (p ^ s) := fun i => ⟨e i % p ^ s, Nat.mod_lt _ hq⟩
  refine ⟨fun a' => if a' = a then y * ∏ i, t i ^ (e i / p ^ s) else 0, ?_⟩
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb, zero_pow hq.ne']) (by simp)]
  simp only [if_true]
  have hti : ∀ i, t i ^ e i = (t i ^ (e i / p ^ s)) ^ (p ^ s) * t i ^ ((a i : ℕ)) := by
    intro i
    rw [← pow_mul, ← pow_add]; congr 1; exact (Nat.div_add_mod' _ _).symm
  rw [Finset.prod_congr rfl (fun i _ => hti i), Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
  ring

theorem isFrobeniusMonomialExpansion_mul (s : ℕ) {c d : B} (hc : IsFrobeniusMonomialExpansion p s t c) (hd : IsFrobeniusMonomialExpansion p s t d) : IsFrobeniusMonomialExpansion p s t (c * d) := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, rfl⟩ := hd
  rw [Finset.sum_mul_sum]
  refine isFrobeniusMonomialExpansion_sum p t s _ _ (fun a _ => isFrobeniusMonomialExpansion_sum p t s _ _ (fun b _ => ?_))
  have hp' : ∏ i, t i ^ ((a i : ℕ) + b i) = (∏ i, t i ^ (a i : ℕ)) * ∏ i, t i ^ (b i : ℕ) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun i _ => pow_add _ _ _)
  have : (x a ^ p ^ s * ∏ i, t i ^ (a i : ℕ)) * (y b ^ p ^ s * ∏ i, t i ^ (b i : ℕ)) =
      (x a * y b) ^ p ^ s * ∏ i, t i ^ ((a i : ℕ) + b i) := by
    rw [mul_pow, hp']; ring
  rw [this]
  exact isFrobeniusMonomialExpansion_pow_mul_prod p t s _ _

theorem isFrobeniusMonomialExpansion_one (s : ℕ) : IsFrobeniusMonomialExpansion p s t 1 := by
  simpa using isFrobeniusMonomialExpansion_pow_mul_prod p t s 1 0

theorem isFrobeniusMonomialExpansion_natCast (s : ℕ) (m : ℕ) : IsFrobeniusMonomialExpansion p s t (m : B) := by
  induction m with
  | zero => simpa using isFrobeniusMonomialExpansion_zero p t s
  | succ m ih => rw [Nat.cast_succ]; exact isFrobeniusMonomialExpansion_add p t s ih (isFrobeniusMonomialExpansion_one p t s)

theorem isFrobeniusMonomialExpansion_neg (s : ℕ) {c : B} (hc : IsFrobeniusMonomialExpansion p s t c) : IsFrobeniusMonomialExpansion p s t (-c) := by
  have h1 : ((p - 1 : ℕ) : B) = -1 := by
    rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have : -c = ((p - 1 : ℕ) : B) * c := by rw [h1, neg_one_mul]
  rw [this]
  exact isFrobeniusMonomialExpansion_mul p t s (isFrobeniusMonomialExpansion_natCast p t s _) hc

theorem isFrobeniusMonomialExpansion_intCast (s : ℕ) (z : ℤ) : IsFrobeniusMonomialExpansion p s t (z : B) := by
  rcases z with m | m
  · simpa using isFrobeniusMonomialExpansion_natCast p t s m
  · rw [Int.cast_negSucc]
    exact isFrobeniusMonomialExpansion_neg p t s (isFrobeniusMonomialExpansion_natCast p t s _)

theorem isFrobeniusMonomialExpansion_coord (s : ℕ) (i : Fin n) : IsFrobeniusMonomialExpansion p s t (t i) := by
  have := isFrobeniusMonomialExpansion_pow_mul_prod p t s 1 (fun j => if j = i then 1 else 0)
  simpa [pow_ite] using this

theorem isFrobeniusMonomialExpansion_algebraMap [Algebra (MvPolynomial (Fin n) ℤ) B]
    (ht : ∀ i, t i = algebraMap (MvPolynomial (Fin n) ℤ) B (MvPolynomial.X i)) (s : ℕ)
    (r : MvPolynomial (Fin n) ℤ) : IsFrobeniusMonomialExpansion p s t (algebraMap (MvPolynomial (Fin n) ℤ) B r) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    have := eq_intCast ((algebraMap (MvPolynomial (Fin n) ℤ) B).comp MvPolynomial.C) a
    rw [RingHom.comp_apply] at this
    rw [this]; exact isFrobeniusMonomialExpansion_intCast p t s a
  | add f g hf hg => rw [map_add]; exact isFrobeniusMonomialExpansion_add p t s hf hg
  | mul_X f i hf => rw [map_mul, ← ht i]; exact isFrobeniusMonomialExpansion_mul p t s hf (isFrobeniusMonomialExpansion_coord p t s i)

theorem isFrobeniusMonomialExpansion_succ (hall : ∀ c : B, IsFrobeniusMonomialExpansion p 1 t c) (s : ℕ) {c : B} (hc : IsFrobeniusMonomialExpansion p s t c) :
    IsFrobeniusMonomialExpansion p (s + 1) t c := by
  obtain ⟨x, rfl⟩ := hc
  refine isFrobeniusMonomialExpansion_sum p t (s + 1) _ _ (fun a _ => ?_)
  obtain ⟨y, hy⟩ := hall (x a)
  rw [hy, sum_pow_char_pow, Finset.sum_mul]
  refine isFrobeniusMonomialExpansion_sum p t (s + 1) _ _ (fun b _ => ?_)
  have h1 : (y b ^ p ^ 1 * ∏ i, t i ^ (b i : ℕ)) ^ p ^ s * ∏ i, t i ^ (a i : ℕ) =
      y b ^ p ^ (s + 1) * ∏ i, t i ^ ((b i : ℕ) * p ^ s + a i) := by
    have e1 : p ^ 1 * p ^ s = p ^ (s + 1) := by ring
    rw [mul_pow, ← pow_mul, e1, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_mul, ← pow_add]
  rw [h1]
  exact isFrobeniusMonomialExpansion_pow_mul_prod p t (s + 1) _ _

theorem isFrobeniusMonomialExpansion_of_forall_one (hall : ∀ c : B, IsFrobeniusMonomialExpansion p 1 t c) (s : ℕ) (c : B) : IsFrobeniusMonomialExpansion p s t c := by
  induction s with
  | zero =>
    refine ⟨fun _ => c, ?_⟩
    have h0 : ∀ (a : Fin n → Fin (p ^ 0)) i, t i ^ (a i : ℕ) = 1 := fun a i => by
      have h1 : (a i : ℕ) < 1 := by simpa using (a i).2
      rw [show (a i : ℕ) = 0 by omega, pow_zero]
    simp only [h0, Finset.prod_const_one, mul_one, pow_zero, pow_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_zero, one_pow, one_smul]
  | succ s ih => exact isFrobeniusMonomialExpansion_succ p t hall s (ih)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion
