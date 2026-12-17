import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.RowDeterminant
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open scoped IntermediateField

section
variable {K : Type u} [Field K] {n : ℕ}

def InFrobeniusSpan (q : ℕ) (y : Fin n → K) (a : K) : Prop :=
  ∃ c : (Fin n → Fin q) → K, a = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ q

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {D : ℕ} {y : Fin n → K}

lemma inFrobeniusSpan_sub {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a - b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c - d, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.sub_apply, sub_pow_char_pow, mul_sub]

lemma inFrobeniusSpan_add {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c + d, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char_pow, mul_add]

lemma inFrobeniusSpan_zero : InFrobeniusSpan (p ^ D) y (0 : K) :=
  ⟨0, by simp [zero_pow (pow_ne_zero D hp.out.ne_zero)]⟩

lemma inFrobeniusSpan_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, InFrobeniusSpan (p ^ D) y (f i)) :
    InFrobeniusSpan (p ^ D) y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inFrobeniusSpan_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact inFrobeniusSpan_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma inFrobeniusSpan_monomial_mul_pow (e : Fin n → ℕ) (f : K) : InFrobeniusSpan (p ^ D) y ((∏ m, y m ^ e m) * f ^ p ^ D) := by
  classical
  have hq : 0 < p ^ D := pow_pos hp.out.pos D
  set I : Fin n → Fin (p ^ D) := fun m => ⟨e m % p ^ D, Nat.mod_lt _ hq⟩
  have hy : ∏ m, y m ^ e m = (∏ m, y m ^ (I m : ℕ)) * (∏ m, y m ^ (e m / p ^ D)) ^ p ^ D := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    simp only [I]
    rw [mul_comm]
    exact (Nat.mod_add_div _ _).symm
  refine ⟨fun J => if J = I then (∏ m, y m ^ (e m / p ^ D)) * f else 0, ?_⟩
  rw [Finset.sum_eq_single I]
  · dsimp only
    rw [if_pos rfl, hy, mul_pow, mul_assoc]
  · intro J _ hJ
    dsimp only
    rw [if_neg hJ, zero_pow (pow_ne_zero D hp.out.ne_zero), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ I) h

lemma inFrobeniusSpan_mul {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a * b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  rw [Finset.sum_mul]
  refine inFrobeniusSpan_sum _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine inFrobeniusSpan_sum _ _ fun J _ => ?_
  have : (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ D * ((∏ m, y m ^ (J m : ℕ)) * d J ^ p ^ D) =
      (∏ m, y m ^ ((I m : ℕ) + J m)) * (c I * d J) ^ p ^ D := by
    simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  rw [this]
  exact inFrobeniusSpan_monomial_mul_pow _ _

lemma inFrobeniusSpan_one : InFrobeniusSpan (p ^ D) y (1 : K) := by
  simpa using inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (fun _ => 0) 1

lemma inFrobeniusSpan_pow {a : K} (ha : InFrobeniusSpan (p ^ D) y a) (e : ℕ) : InFrobeniusSpan (p ^ D) y (a ^ e) := by
  induction e with
  | zero => simpa using inFrobeniusSpan_one
  | succ e ih =>
    rw [pow_succ]
    exact inFrobeniusSpan_mul ih ha

lemma inFrobeniusSpan_pow_char_pow (f : K) : InFrobeniusSpan (p ^ D) y (f ^ p ^ D) := by
  simpa using inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (fun _ => 0) f

lemma inFrobeniusSpan_inv {a : K} (ha : InFrobeniusSpan (p ^ D) y a) : InFrobeniusSpan (p ^ D) y a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]
    exact inFrobeniusSpan_zero
  have hq : 0 < p ^ D := pow_pos hp.out.pos D
  have : a⁻¹ = a ^ (p ^ D - 1) * (a⁻¹) ^ p ^ D := by
    rw [inv_pow]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hq
    rw [he, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [this]
  exact inFrobeniusSpan_mul (inFrobeniusSpan_pow ha _) (inFrobeniusSpan_pow_char_pow _)

variable (p D y) in
def frobeniusSpanSubfield : Subfield K where
  carrier := {a | InFrobeniusSpan (p ^ D) y a}
  zero_mem' := inFrobeniusSpan_zero
  one_mem' := inFrobeniusSpan_one
  add_mem' := inFrobeniusSpan_add
  mul_mem' := inFrobeniusSpan_mul
  neg_mem' := fun {a} ha => by simpa using inFrobeniusSpan_sub inFrobeniusSpan_zero ha
  inv_mem' := fun _ ha => inFrobeniusSpan_inv ha

open IntermediateField in
theorem exists_inFrobeniusSpan_of_trdeg_eq {k : Type u} [Field k] [Desingularization.PerfectBaseField k] [Algebra k K] [Algebra.EssFiniteType k K]
    (hn : (n : Cardinal.{u}) = Algebra.trdeg k K) (D : ℕ) : ∃ y : Fin n → K, ∀ a : K, InFrobeniusSpan (p ^ D) y a := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hc : s.card = n := by
    have := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_coe_finset, ← hn] at this
    exact_mod_cast this
  set e := s.equivFinOfCardEq hc
  set y : Fin n → K := fun m => (e.symm m : K)
  refine ⟨y, fun x => ?_⟩
  have hkV : ∀ c : k, algebraMap k K c ∈ frobeniusSpanSubfield p D y := fun c => by
    have : CharP k p := (RingHom.charP_iff_charP (algebraMap k K) p).2 inferInstance
    obtain ⟨z, hz⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p D c
    rw [← hz, map_pow]
    exact inFrobeniusSpan_pow_char_pow _
  set V' : IntermediateField k K := (frobeniusSpanSubfield p D y).toIntermediateField hkV
  have hB : adjoin k (s : Set K) ≤ V' := by
    rw [adjoin_le_iff]
    intro z hz
    have hze : z = y (e ⟨z, hz⟩) := by simp [y]
    change InFrobeniusSpan (p ^ D) y z
    rw [hze]
    simpa [Finset.prod_pow_eq_pow_sum, Pi.single_apply] using
      inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (Pi.single (e ⟨z, hz⟩) 1) 1
  set B := adjoin k (s : Set K)
  set V'' : IntermediateField B K := (frobeniusSpanSubfield p D y).toIntermediateField (fun b => hB b.2)
  have : CharP V'' p := (RingHom.charP_iff_charP (algebraMap V'' K) p).2 inferInstance
  have : ExpChar V'' p := ExpChar.prime hp.out
  have hs' : IsSeparable V'' x := (Algebra.IsSeparable.isSeparable B x).tower_top V''
  have : Algebra.IsSeparable V'' V''⟮x⟯ := (isSeparable_adjoin_simple_iff_isSeparable V'' K).2 hs'
  have : IsPurelyInseparable V'' V''⟮x⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem V'' K p).2 ⟨D, ⟨⟨x ^ p ^ D, inFrobeniusSpan_pow_char_pow x⟩, rfl⟩⟩
  have hx' := mem_adjoin_simple_self V'' x
  rw [V''⟮x⟯.eq_bot_of_isPurelyInseparable_of_isSeparable, mem_bot] at hx'
  obtain ⟨z, hz⟩ := hx'
  rw [← hz]
  exact z.2

end
end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
