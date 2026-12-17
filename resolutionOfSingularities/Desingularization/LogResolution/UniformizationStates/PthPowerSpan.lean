import Desingularization.LogResolution.UniformizationStates.OrthonormalPowerBasis
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]
variable {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)

def restrictedMonomial (I : σ → Fin p) : M := ∏ m, w m ^ (I m : ℕ)

def pthPowerSpan : Set M := {x | ∃ a : (σ → Fin p) → M, (∀ I, a I ∈ F0) ∧ x = ∑ I, restrictedMonomial w I * a I ^ p}

variable {F0 w}

lemma zero_mem_pthPowerSpan : (0 : M) ∈ pthPowerSpan (p := p) F0 w :=
  ⟨fun _ => 0, fun _ => F0.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_pthPowerSpan {x y : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (hy : y ∈ pthPowerSpan (p := p) F0 w) :
    x + y ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, fun I => F0.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, add_pow_char]; ring

lemma mul_pow_mem_pthPowerSpan {x c : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (hc : c ∈ F0) :
    x * c ^ p ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => F0.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma restrictedMonomial_mul_pow_mem_pthPowerSpan (I : σ → Fin p) {c : M} (hc : c ∈ F0) : restrictedMonomial w I * c ^ p ∈ pthPowerSpan (p := p) F0 w := by
  refine ⟨fun J => if J = I then c else 0, fun J => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hc, F0.zero_mem]
  · rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
    · simp

lemma prod_pow_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) (n : σ → ℕ) : ∏ m, w m ^ n m ∈ pthPowerSpan (p := p) F0 w := by
  have hp0 : 0 < p := hp.out.pos
  have : ∏ m, w m ^ n m = restrictedMonomial w (fun m => ⟨n m % p, Nat.mod_lt _ hp0⟩) * (∏ m, w m ^ (n m / p)) ^ p := by
    rw [restrictedMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rw [this]
  exact restrictedMonomial_mul_pow_mem_pthPowerSpan _ (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)

lemma sum_mem_pthPowerSpan {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, f i ∈ pthPowerSpan (p := p) F0 w) :
    ∑ i ∈ s, f i ∈ pthPowerSpan (p := p) F0 w :=
  Finset.sum_induction _ _ (fun _ _ => add_mem_pthPowerSpan) zero_mem_pthPowerSpan h

lemma mul_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x y : M} (hx : x ∈ pthPowerSpan (p := p) F0 w)
    (hy : y ∈ pthPowerSpan (p := p) F0 w) : x * y ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_pthPowerSpan _ _ fun I _ => sum_mem_pthPowerSpan _ _ fun J _ => ?_
  have : restrictedMonomial w I * a I ^ p * (restrictedMonomial w J * b J ^ p) =
      (∏ m, w m ^ ((I m : ℕ) + J m)) * (a I * b J) ^ p := by
    simp only [restrictedMonomial, pow_add, Finset.prod_mul_distrib, mul_pow]; ring
  rw [this]
  exact mul_pow_mem_pthPowerSpan (prod_pow_mem_pthPowerSpan hw _) (F0.mul_mem (ha I) (hb J))

lemma one_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) : (1 : M) ∈ pthPowerSpan (p := p) F0 w := by
  simpa using prod_pow_mem_pthPowerSpan (p := p) hw (fun _ => 0)

lemma pow_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (n : ℕ) :
    x ^ n ∈ pthPowerSpan (p := p) F0 w := by
  induction n with
  | zero => simpa using one_mem_pthPowerSpan (p := p) hw
  | succ n ih => rw [pow_succ]; exact mul_mem_pthPowerSpan hw ih hx

lemma mem_of_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) : x ∈ F0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact F0.sum_mem fun I _ => F0.mul_mem (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)
    (F0.pow_mem (ha I) _)

lemma neg_one_pow_char : (-1 : M) ^ p = -1 := by
  have h : ((1 : M) + -1) ^ p = 1 ^ p + (-1) ^ p := by rw [add_pow_char]
  rw [add_neg_cancel, zero_pow hp.out.ne_zero, one_pow] at h
  linear_combination -h

def pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) : Subfield M where
  carrier := pthPowerSpan (p := p) F0 w
  mul_mem' := mul_mem_pthPowerSpan hw
  one_mem' := one_mem_pthPowerSpan hw
  add_mem' := add_mem_pthPowerSpan
  zero_mem' := zero_mem_pthPowerSpan
  neg_mem' := by
    intro x hx
    have := mul_pow_mem_pthPowerSpan (p := p) hx (F0.neg_mem F0.one_mem)
    rwa [neg_one_pow_char, mul_neg_one] at this
  inv_mem' := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_pthPowerSpan
    have hxF := mem_of_mem_pthPowerSpan hw hx
    have := mul_pow_mem_pthPowerSpan (p := p) (pow_mem_pthPowerSpan hw hx (p - 1)) (F0.inv_mem hxF)
    have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
      rw [show x⁻¹ ^ p = x⁻¹ ^ (p - 1) * x⁻¹ by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
    rwa [e] at this

lemma apply_mem_pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) (m : σ) : w m ∈ pthPowerSpanSubfield (p := p) hw := by
  have := prod_pow_mem_pthPowerSpan (p := p) hw (Pi.single m 1)
  rwa [Fintype.prod_eq_single m (fun m' hm' => by simp [hm']), Pi.single_eq_same,
    pow_one] at this

lemma pow_mem_pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) {c : M} (hc : c ∈ F0) : c ^ p ∈ pthPowerSpanSubfield (p := p) hw := by
  have := mul_pow_mem_pthPowerSpan (p := p) (one_mem_pthPowerSpan hw) hc
  rwa [one_mul] at this

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan
