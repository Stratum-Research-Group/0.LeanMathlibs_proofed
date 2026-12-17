import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthonormalPowerBasis
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]
variable {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)

def reducedMonomial (I : σ → Fin p) : M := ∏ m, w m ^ (I m : ℕ)

def monomialPowSpan : Set M := {x | ∃ a : (σ → Fin p) → M, (∀ I, a I ∈ F0) ∧ x = ∑ I, reducedMonomial w I * a I ^ p}

variable {F0 w}

lemma zero_mem_monomialPowSpan : (0 : M) ∈ monomialPowSpan (p := p) F0 w :=
  ⟨fun _ => 0, fun _ => F0.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_monomialPowSpan {x y : M} (hx : x ∈ monomialPowSpan (p := p) F0 w) (hy : y ∈ monomialPowSpan (p := p) F0 w) :
    x + y ∈ monomialPowSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, fun I => F0.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, add_pow_char]; ring

lemma mul_pow_char_mem_monomialPowSpan {x c : M} (hx : x ∈ monomialPowSpan (p := p) F0 w) (hc : c ∈ F0) :
    x * c ^ p ∈ monomialPowSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => F0.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma reducedMonomial_mul_pow_mem_monomialPowSpan (I : σ → Fin p) {c : M} (hc : c ∈ F0) : reducedMonomial w I * c ^ p ∈ monomialPowSpan (p := p) F0 w := by
  refine ⟨fun J => if J = I then c else 0, fun J => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hc, F0.zero_mem]
  · rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
    · simp

lemma prod_pow_mem_monomialPowSpan (hw : ∀ m, w m ∈ F0) (n : σ → ℕ) : ∏ m, w m ^ n m ∈ monomialPowSpan (p := p) F0 w := by
  have hp0 : 0 < p := hp.out.pos
  have : ∏ m, w m ^ n m = reducedMonomial w (fun m => ⟨n m % p, Nat.mod_lt _ hp0⟩) * (∏ m, w m ^ (n m / p)) ^ p := by
    rw [reducedMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rw [this]
  exact reducedMonomial_mul_pow_mem_monomialPowSpan _ (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)

lemma sum_mem_monomialPowSpan {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, f i ∈ monomialPowSpan (p := p) F0 w) :
    ∑ i ∈ s, f i ∈ monomialPowSpan (p := p) F0 w :=
  Finset.sum_induction _ _ (fun _ _ => add_mem_monomialPowSpan) zero_mem_monomialPowSpan h

lemma mul_mem_monomialPowSpan (hw : ∀ m, w m ∈ F0) {x y : M} (hx : x ∈ monomialPowSpan (p := p) F0 w)
    (hy : y ∈ monomialPowSpan (p := p) F0 w) : x * y ∈ monomialPowSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_monomialPowSpan _ _ fun I _ => sum_mem_monomialPowSpan _ _ fun J _ => ?_
  have : reducedMonomial w I * a I ^ p * (reducedMonomial w J * b J ^ p) =
      (∏ m, w m ^ ((I m : ℕ) + J m)) * (a I * b J) ^ p := by
    simp only [reducedMonomial, pow_add, Finset.prod_mul_distrib, mul_pow]; ring
  rw [this]
  exact mul_pow_char_mem_monomialPowSpan (prod_pow_mem_monomialPowSpan hw _) (F0.mul_mem (ha I) (hb J))

lemma one_mem_monomialPowSpan (hw : ∀ m, w m ∈ F0) : (1 : M) ∈ monomialPowSpan (p := p) F0 w := by
  simpa using prod_pow_mem_monomialPowSpan (p := p) hw (fun _ => 0)

lemma pow_mem_monomialPowSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ monomialPowSpan (p := p) F0 w) (n : ℕ) :
    x ^ n ∈ monomialPowSpan (p := p) F0 w := by
  induction n with
  | zero => simpa using one_mem_monomialPowSpan (p := p) hw
  | succ n ih => rw [pow_succ]; exact mul_mem_monomialPowSpan hw ih hx

lemma mem_of_mem_monomialPowSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ monomialPowSpan (p := p) F0 w) : x ∈ F0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact F0.sum_mem fun I _ => F0.mul_mem (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)
    (F0.pow_mem (ha I) _)

lemma neg_one_pow_char : (-1 : M) ^ p = -1 := by
  have h : ((1 : M) + -1) ^ p = 1 ^ p + (-1) ^ p := by rw [add_pow_char]
  rw [add_neg_cancel, zero_pow hp.out.ne_zero, one_pow] at h
  linear_combination -h

def monomialPowSpanSubfield (hw : ∀ m, w m ∈ F0) : Subfield M where
  carrier := monomialPowSpan (p := p) F0 w
  mul_mem' := mul_mem_monomialPowSpan hw
  one_mem' := one_mem_monomialPowSpan hw
  add_mem' := add_mem_monomialPowSpan
  zero_mem' := zero_mem_monomialPowSpan
  neg_mem' := by
    intro x hx
    have := mul_pow_char_mem_monomialPowSpan (p := p) hx (F0.neg_mem F0.one_mem)
    rwa [neg_one_pow_char, mul_neg_one] at this
  inv_mem' := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_monomialPowSpan
    have hxF := mem_of_mem_monomialPowSpan hw hx
    have := mul_pow_char_mem_monomialPowSpan (p := p) (pow_mem_monomialPowSpan hw hx (p - 1)) (F0.inv_mem hxF)
    have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
      rw [show x⁻¹ ^ p = x⁻¹ ^ (p - 1) * x⁻¹ by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
    rwa [e] at this

lemma apply_mem_monomialPowSpanSubfield (hw : ∀ m, w m ∈ F0) (m : σ) : w m ∈ monomialPowSpanSubfield (p := p) hw := by
  have := prod_pow_mem_monomialPowSpan (p := p) hw (Pi.single m 1)
  rwa [Fintype.prod_eq_single m (fun m' hm' => by simp [hm']), Pi.single_eq_same,
    pow_one] at this

lemma pow_char_mem_monomialPowSpanSubfield (hw : ∀ m, w m ∈ F0) {c : M} (hc : c ∈ F0) : c ^ p ∈ monomialPowSpanSubfield (p := p) hw := by
  have := mul_pow_char_mem_monomialPowSpan (p := p) (one_mem_monomialPowSpan hw) hc
  rwa [one_mul] at this

end Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis
