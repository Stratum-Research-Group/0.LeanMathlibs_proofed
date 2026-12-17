import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthonormalSystem
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]
variable {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)

def monicPolynomial (I : σ → Fin p) : M := ∏ m, w m ^ (I m : ℕ)

def SupportSet : Set M := {x | ∃ a : (σ → Fin p) → M, (∀ I, a I ∈ F0) ∧ x = ∑ I, monicPolynomial w I * a I ^ p}

variable {F0 w}

lemma zero_mem_subset : (0 : M) ∈ SupportSet (p := p) F0 w :=
  ⟨fun _ => 0, fun _ => F0.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_subset {x y : M} (hx : x ∈ SupportSet (p := p) F0 w) (hy : y ∈ SupportSet (p := p) F0 w) :
    x + y ∈ SupportSet (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, fun I => F0.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, add_pow_char]; ring

lemma mul_char_mem_subset {x c : M} (hx : x ∈ SupportSet (p := p) F0 w) (hc : c ∈ F0) :
    x * c ^ p ∈ SupportSet (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => F0.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma term_mem_subset (I : σ → Fin p) {c : M} (hc : c ∈ F0) : monicPolynomial w I * c ^ p ∈ SupportSet (p := p) F0 w := by
  refine ⟨fun J => if J = I then c else 0, fun J => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hc, F0.zero_mem]
  · rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
    · simp

lemma subset_mono (hw : ∀ m, w m ∈ F0) (n : σ → ℕ) : ∏ m, w m ^ n m ∈ SupportSet (p := p) F0 w := by
  have hp0 : 0 < p := hp.out.pos
  have : ∏ m, w m ^ n m = monicPolynomial w (fun m => ⟨n m % p, Nat.mod_lt _ hp0⟩) * (∏ m, w m ^ (n m / p)) ^ p := by
    rw [monicPolynomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rw [this]
  exact term_mem_subset _ (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)

lemma sum_mem_subset {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, f i ∈ SupportSet (p := p) F0 w) :
    ∑ i ∈ s, f i ∈ SupportSet (p := p) F0 w :=
  Finset.sum_induction _ _ (fun _ _ => add_mem_subset) zero_mem_subset h

lemma mul_mem_subset (hw : ∀ m, w m ∈ F0) {x y : M} (hx : x ∈ SupportSet (p := p) F0 w)
    (hy : y ∈ SupportSet (p := p) F0 w) : x * y ∈ SupportSet (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_subset _ _ fun I _ => sum_mem_subset _ _ fun J _ => ?_
  have : monicPolynomial w I * a I ^ p * (monicPolynomial w J * b J ^ p) =
      (∏ m, w m ^ ((I m : ℕ) + J m)) * (a I * b J) ^ p := by
    simp only [monicPolynomial, pow_add, Finset.prod_mul_distrib, mul_pow]; ring
  rw [this]
  exact mul_char_mem_subset (subset_mono hw _) (F0.mul_mem (ha I) (hb J))

lemma one_mem_subset (hw : ∀ m, w m ∈ F0) : (1 : M) ∈ SupportSet (p := p) F0 w := by
  simpa using subset_mono (p := p) hw (fun _ => 0)

lemma pow_mem_subset (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ SupportSet (p := p) F0 w) (n : ℕ) :
    x ^ n ∈ SupportSet (p := p) F0 w := by
  induction n with
  | zero => simpa using one_mem_subset (p := p) hw
  | succ n ih => rw [pow_succ]; exact mul_mem_subset hw ih hx

lemma subset_le (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ SupportSet (p := p) F0 w) : x ∈ F0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact F0.sum_mem fun I _ => F0.mul_mem (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)
    (F0.pow_mem (ha I) _)

lemma neg_one_pow_char : (-1 : M) ^ p = -1 := by
  have h : ((1 : M) + -1) ^ p = 1 ^ p + (-1) ^ p := by rw [add_pow_char]
  rw [add_neg_cancel, zero_pow hp.out.ne_zero, one_pow] at h
  linear_combination -h

def SupportSubspace (hw : ∀ m, w m ∈ F0) : Subfield M where
  carrier := SupportSet (p := p) F0 w
  mul_mem' := mul_mem_subset hw
  one_mem' := one_mem_subset hw
  add_mem' := add_mem_subset
  zero_mem' := zero_mem_subset
  neg_mem' := by
    intro x hx
    have := mul_char_mem_subset (p := p) hx (F0.neg_mem F0.one_mem)
    rwa [neg_one_pow_char, mul_neg_one] at this
  inv_mem' := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_subset
    have hxF := subset_le hw hx
    have := mul_char_mem_subset (p := p) (pow_mem_subset hw hx (p - 1)) (F0.inv_mem hxF)
    have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
      rw [show x⁻¹ ^ p = x⁻¹ ^ (p - 1) * x⁻¹ by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
    rwa [e] at this

lemma generator_mem_subring (hw : ∀ m, w m ∈ F0) (m : σ) : w m ∈ SupportSubspace (p := p) hw := by
  have := subset_mono (p := p) hw (Pi.single m 1)
  rwa [Fintype.prod_eq_single m (fun m' hm' => by simp [hm']), Pi.single_eq_same,
    pow_one] at this

lemma pow_char_mem_subring (hw : ∀ m, w m ∈ F0) {c : M} (hc : c ∈ F0) : c ^ p ∈ SupportSubspace (p := p) hw := by
  have := mul_char_mem_subset (p := p) (one_mem_subset hw) hc
  rwa [one_mul] at this

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction
