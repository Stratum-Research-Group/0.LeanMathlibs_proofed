import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GoodMonomials

open Submodule

variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {N : ℕ} (a : Fin N → A)

def monomial (e : Fin N → ℕ) : A := ∏ s, a s ^ e s

def weight (e : Fin N → ℕ) : ℕ := ∑ s, e s * 2 ^ (s : ℕ)

theorem monomial_add (e e' : Fin N → ℕ) : monomial a (e + e') = monomial a e * monomial a e' := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

theorem weight_add (e e' : Fin N → ℕ) : weight (e + e') = weight e + weight e' := by
  simp [weight, add_mul, Finset.sum_add_distrib]

theorem monomial_zero : monomial a 0 = 1 := by simp [monomial]

theorem weight_zero : weight (0 : Fin N → ℕ) = 0 := by simp [weight]

theorem monomial_single (s : Fin N) : monomial a (Pi.single s 1) = a s := by
  simp [monomial, Pi.single_apply]

theorem weight_single (s : Fin N) : weight (Pi.single s 1 : Fin N → ℕ) = 2 ^ (s : ℕ) := by
  simp [weight, Pi.single_apply]

def weightedSet (P : ℕ → Prop) : Submodule κ A := span κ (monomial a '' {e | P (weight e)})

theorem witness_mul (P Q R : ℕ → Prop) (h : ∀ i j, P i → Q j → R (i + j)) :
    weightedSet (κ := κ) a P * weightedSet a Q ≤ weightedSet a R := by
  rw [weightedSet, weightedSet, span_mul_span]
  apply span_mono
  rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨e', he', rfl⟩, rfl⟩
  exact ⟨e + e', by simp only [Set.mem_ofPred_eq, weight_add]; exact h _ _ he he', monomial_add a e e'⟩

theorem witness_mono {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) : weightedSet (κ := κ) a P ≤ weightedSet a Q :=
  span_mono (Set.image_mono fun e he => h _ he)

theorem witness_false : weightedSet (κ := κ) a (fun _ => False) = ⊥ := by simp [weightedSet]

theorem monomial_mem {P : ℕ → Prop} (e : Fin N → ℕ) (h : P (weight e)) : monomial a e ∈ weightedSet (κ := κ) a P :=
  subset_span ⟨e, h, rfl⟩

variable (g : A →ₐ[κ] A)

def IsGood (w : ℕ) (x : A) : Prop := x ∈ weightedSet (κ := κ) a (· ≤ w) ∧ g x - x ∈ weightedSet (κ := κ) a (· < w)

theorem isGood_mul {u v : ℕ} {x y : A} (hx : IsGood a g u x) (hy : IsGood a g v y) :
    IsGood a g (u + v) (x * y) := by
  have e : g (x * y) - x * y = x * (g y - y) + (g x - x) * y + (g x - x) * (g y - y) := by
    rw [map_mul]; ring
  refine ⟨witness_mul a _ _ _ (fun i j (hi : i ≤ u) (hj : j ≤ v) => (by omega : i + j ≤ u + v))
    (mul_mem_mul hx.1 hy.1), ?_⟩
  rw [e]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact witness_mul a (· ≤ u) (· < v) _ (fun i j (hi : i ≤ u) (hj : j < v) => (by omega : i + j < u + v))
      (mul_mem_mul hx.1 hy.2)
  · exact witness_mul a (· < u) (· ≤ v) _ (fun i j (hi : i < u) (hj : j ≤ v) => (by omega : i + j < u + v))
      (mul_mem_mul hx.2 hy.1)
  · exact witness_mul a (· < u) (· < v) _ (fun i j (hi : i < u) (hj : j < v) => (by omega : i + j < u + v))
      (mul_mem_mul hx.2 hy.2)

theorem isGood_of_le {u u' : ℕ} (h : u ≤ u') {x : A} (hx : IsGood a g u x) : IsGood a g u' x :=
  ⟨witness_mono a (fun i (hi : i ≤ u) => (by omega : i ≤ u')) hx.1,
    witness_mono a (fun i (hi : i < u) => (by omega : i < u')) hx.2⟩

theorem isGood_one : IsGood a g 0 1 := by
  refine ⟨?_, by simp⟩
  rw [← monomial_zero a]; exact monomial_mem a 0 (weight_zero).le

theorem isGood_generator (s : Fin N) (hs : g (a s) - a s ∈ span κ (a '' {s' | s' < s})) :
    IsGood a g (2 ^ (s : ℕ)) (a s) := by
  refine ⟨?_, ?_⟩
  · rw [← monomial_single a s]; exact monomial_mem a _ (weight_single s).le
  · refine (span_le.mpr ?_) hs
    rintro _ ⟨s', hs', rfl⟩
    rw [← monomial_single a s']
    refine monomial_mem a _ ?_
    show weight _ < _
    rw [weight_single]
    exact Nat.pow_lt_pow_right (by norm_num) hs'

theorem isGood_pow {w : ℕ} {x : A} (hx : IsGood a g w x) (n : ℕ) : IsGood a g (n * w) (x ^ n) := by
  induction n with
  | zero => simpa using isGood_one a g
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact isGood_mul a g ih hx

theorem isGood_prod (hgen : ∀ s : Fin N, IsGood a g (2 ^ (s : ℕ)) (a s)) (e : Fin N → ℕ) (t : Finset (Fin N)) :
    IsGood a g (∑ s ∈ t, e s * 2 ^ (s : ℕ)) (∏ s ∈ t, a s ^ e s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isGood_one a g
  | insert s t hs ih =>
    rw [Finset.sum_insert hs, Finset.prod_insert hs]
    exact isGood_mul a g (isGood_pow a g (hgen s) (e s)) ih

theorem isGood_of_mem (hgen : ∀ s : Fin N, IsGood a g (2 ^ (s : ℕ)) (a s)) {w : ℕ} {x : A}
    (hx : x ∈ weightedSet (κ := κ) a (· ≤ w)) : IsGood a g w x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, he, rfl⟩ := hy
    exact isGood_of_le a g he (isGood_prod a g hgen e Finset.univ : IsGood a g (weight e) (monomial a e))
  | zero => exact ⟨zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    refine ⟨add_mem hy.1 hz.1, ?_⟩
    rw [map_add]; convert add_mem hy.2 hz.2 using 1; ring
  | smul c y _ hy =>
    refine ⟨smul_mem _ c hy.1, ?_⟩
    rw [map_smul, ← smul_sub]; exact smul_mem _ c hy.2

theorem exists_index_mem (hadj : Algebra.adjoin κ (Set.range a) = ⊤) (x : A) :
    ∃ w, x ∈ weightedSet (κ := κ) a (· ≤ w) := by
  have hx : x ∈ Algebra.adjoin κ (Set.range a) := hadj ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact ⟨2 ^ (s : ℕ), by rw [← monomial_single a s]; exact monomial_mem a _ (weight_single s).le⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← monomial_zero a]
    exact smul_mem _ c (monomial_mem a 0 (weight_zero).le)
  | add y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy; obtain ⟨v, hv⟩ := hz
    exact ⟨max u v, add_mem (witness_mono a (fun i (hi : i ≤ u) => le_trans hi (le_max_left u v)) hu)
      (witness_mono a (fun i (hi : i ≤ v) => le_trans hi (le_max_right u v)) hv)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy; obtain ⟨v, hv⟩ := hz
    exact ⟨u + v, witness_mul a _ _ _ (fun i j (hi : i ≤ u) (hj : j ≤ v) => (by omega : i + j ≤ u + v))
      (mul_mem_mul hu hv)⟩

theorem exists_apply_eq_self (Γ : Set (A ≃ₐ[κ] A))
    (hgen : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s}))
    (hadj : Algebra.adjoin κ (Set.range a) = ⊤) (J : Submodule κ A) (hJ : ∃ d ∈ J, d ≠ 0)
    (hst : ∀ g ∈ Γ, ∀ x ∈ J, g x ∈ J) : ∃ d ∈ J, d ≠ 0 ∧ ∀ g ∈ Γ, g d = d := by
  classical
  have hex : ∃ w, ∃ d ∈ J, d ≠ 0 ∧ d ∈ weightedSet (κ := κ) a (· ≤ w) := by
    obtain ⟨d, hd, hd0⟩ := hJ
    obtain ⟨w, hw⟩ := exists_index_mem a hadj d
    exact ⟨w, d, hd, hd0, hw⟩
  obtain ⟨d, hd, hd0, hdw⟩ := Nat.find_spec hex
  refine ⟨d, hd, hd0, fun g hg => ?_⟩
  have hG := isGood_of_mem a (g : A →ₐ[κ] A) (fun s : Fin N => isGood_generator a _ s (hgen g hg s)) hdw
  have hG2 : g d - d ∈ weightedSet (κ := κ) a (· < Nat.find hex) := hG.2
  by_contra hne
  have h1 : g d - d ∈ J := sub_mem (hst g hg d hd) hd
  have h2 : g d - d ≠ 0 := sub_ne_zero.mpr hne
  rcases h : Nat.find hex with _ | m
  · have := witness_mono (κ := κ) a (Q := fun _ => False) (fun i (hi : i < Nat.find hex) => by omega) hG2
    rw [witness_false] at this
    exact h2 ((Submodule.mem_bot κ).mp this)
  · exact Nat.find_min hex (by omega : m < Nat.find hex)
      ⟨g d - d, h1, h2, witness_mono a (fun i (hi : i < Nat.find hex) => (by omega : i ≤ m)) hG2⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GoodMonomials
