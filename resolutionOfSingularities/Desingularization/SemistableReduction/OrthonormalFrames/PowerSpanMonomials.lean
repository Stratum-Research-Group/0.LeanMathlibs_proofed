import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.RowDeterminant
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
open scoped IntermediateField

section
variable {K : Type u} [Field K] {n : ℕ}

def MemPowSpanMonomials (q : ℕ) (y : Fin n → K) (a : K) : Prop :=
  ∃ c : (Fin n → Fin q) → K, a = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ q

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {D : ℕ} {y : Fin n → K}

lemma memPowSpanMonomials_sub {a b : K} (ha : MemPowSpanMonomials (p ^ D) y a) (hb : MemPowSpanMonomials (p ^ D) y b) : MemPowSpanMonomials (p ^ D) y (a - b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c - d, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.sub_apply, sub_pow_char_pow, mul_sub]

lemma memPowSpanMonomials_add {a b : K} (ha : MemPowSpanMonomials (p ^ D) y a) (hb : MemPowSpanMonomials (p ^ D) y b) : MemPowSpanMonomials (p ^ D) y (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c + d, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char_pow, mul_add]

lemma memPowSpanMonomials_zero : MemPowSpanMonomials (p ^ D) y (0 : K) :=
  ⟨0, by simp [zero_pow (pow_ne_zero D hp.out.ne_zero)]⟩

lemma memPowSpanMonomials_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, MemPowSpanMonomials (p ^ D) y (f i)) :
    MemPowSpanMonomials (p ^ D) y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using memPowSpanMonomials_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact memPowSpanMonomials_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma memPowSpanMonomials_prod_pow_mul_pow (e : Fin n → ℕ) (f : K) : MemPowSpanMonomials (p ^ D) y ((∏ m, y m ^ e m) * f ^ p ^ D) := by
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

lemma memPowSpanMonomials_mul {a b : K} (ha : MemPowSpanMonomials (p ^ D) y a) (hb : MemPowSpanMonomials (p ^ D) y b) : MemPowSpanMonomials (p ^ D) y (a * b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  rw [Finset.sum_mul]
  refine memPowSpanMonomials_sum _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine memPowSpanMonomials_sum _ _ fun J _ => ?_
  have : (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ D * ((∏ m, y m ^ (J m : ℕ)) * d J ^ p ^ D) =
      (∏ m, y m ^ ((I m : ℕ) + J m)) * (c I * d J) ^ p ^ D := by
    simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  rw [this]
  exact memPowSpanMonomials_prod_pow_mul_pow _ _

lemma memPowSpanMonomials_one : MemPowSpanMonomials (p ^ D) y (1 : K) := by
  simpa using memPowSpanMonomials_prod_pow_mul_pow (y := y) (D := D) (fun _ => 0) 1

lemma memPowSpanMonomials_pow {a : K} (ha : MemPowSpanMonomials (p ^ D) y a) (e : ℕ) : MemPowSpanMonomials (p ^ D) y (a ^ e) := by
  induction e with
  | zero => simpa using memPowSpanMonomials_one
  | succ e ih =>
    rw [pow_succ]
    exact memPowSpanMonomials_mul ih ha

lemma memPowSpanMonomials_iterateFrobenius (f : K) : MemPowSpanMonomials (p ^ D) y (f ^ p ^ D) := by
  simpa using memPowSpanMonomials_prod_pow_mul_pow (y := y) (D := D) (fun _ => 0) f

lemma memPowSpanMonomials_inv {a : K} (ha : MemPowSpanMonomials (p ^ D) y a) : MemPowSpanMonomials (p ^ D) y a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]
    exact memPowSpanMonomials_zero
  have hq : 0 < p ^ D := pow_pos hp.out.pos D
  have : a⁻¹ = a ^ (p ^ D - 1) * (a⁻¹) ^ p ^ D := by
    rw [inv_pow]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hq
    rw [he, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [this]
  exact memPowSpanMonomials_mul (memPowSpanMonomials_pow ha _) (memPowSpanMonomials_iterateFrobenius _)

variable (p D y) in
def powSpanMonomialsSubfield : Subfield K where
  carrier := {a | MemPowSpanMonomials (p ^ D) y a}
  zero_mem' := memPowSpanMonomials_zero
  one_mem' := memPowSpanMonomials_one
  add_mem' := memPowSpanMonomials_add
  mul_mem' := memPowSpanMonomials_mul
  neg_mem' := fun {a} ha => by simpa using memPowSpanMonomials_sub memPowSpanMonomials_zero ha
  inv_mem' := fun _ ha => memPowSpanMonomials_inv ha

open IntermediateField in
theorem exists_forall_memPowSpanMonomials_of_trdeg_eq {k : Type u} [Field k] [Desingularization.PerfectBaseField k] [Algebra k K] [Algebra.EssFiniteType k K]
    (hn : (n : Cardinal.{u}) = Algebra.trdeg k K) (D : ℕ) : ∃ y : Fin n → K, ∀ a : K, MemPowSpanMonomials (p ^ D) y a := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hc : s.card = n := by
    have := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_coe_finset, ← hn] at this
    exact_mod_cast this
  set e := s.equivFinOfCardEq hc
  set y : Fin n → K := fun m => (e.symm m : K)
  refine ⟨y, fun x => ?_⟩
  have hkV : ∀ c : k, algebraMap k K c ∈ powSpanMonomialsSubfield p D y := fun c => by
    have : CharP k p := (RingHom.charP_iff_charP (algebraMap k K) p).2 inferInstance
    obtain ⟨z, hz⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p D c
    rw [← hz, map_pow]
    exact memPowSpanMonomials_iterateFrobenius _
  set V' : IntermediateField k K := (powSpanMonomialsSubfield p D y).toIntermediateField hkV
  have hB : adjoin k (s : Set K) ≤ V' := by
    rw [adjoin_le_iff]
    intro z hz
    have hze : z = y (e ⟨z, hz⟩) := by simp [y]
    change MemPowSpanMonomials (p ^ D) y z
    rw [hze]
    simpa [Finset.prod_pow_eq_pow_sum, Pi.single_apply] using
      memPowSpanMonomials_prod_pow_mul_pow (y := y) (D := D) (Pi.single (e ⟨z, hz⟩) 1) 1
  set B := adjoin k (s : Set K)
  set V'' : IntermediateField B K := (powSpanMonomialsSubfield p D y).toIntermediateField (fun b => hB b.2)
  have : CharP V'' p := (RingHom.charP_iff_charP (algebraMap V'' K) p).2 inferInstance
  have : ExpChar V'' p := ExpChar.prime hp.out
  have hs' : IsSeparable V'' x := (Algebra.IsSeparable.isSeparable B x).tower_top V''
  have : Algebra.IsSeparable V'' V''⟮x⟯ := (isSeparable_adjoin_simple_iff_isSeparable V'' K).2 hs'
  have : IsPurelyInseparable V'' V''⟮x⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem V'' K p).2 ⟨D, ⟨⟨x ^ p ^ D, memPowSpanMonomials_iterateFrobenius x⟩, rfl⟩⟩
  have hx' := mem_adjoin_simple_self V'' x
  rw [V''⟮x⟯.eq_bot_of_isPurelyInseparable_of_isSeparable, mem_bot] at hx'
  obtain ⟨z, hz⟩ := hx'
  rw [← hz]
  exact z.2

end
end Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
