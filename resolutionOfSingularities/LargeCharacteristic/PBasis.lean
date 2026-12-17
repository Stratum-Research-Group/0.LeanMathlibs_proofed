import Mathlib

namespace LargeCharacteristic

section PBasis

variable {R : Type*} [CommRing R] (p : ℕ) {ι : Type*}

noncomputable def PBasis.monomial (b : ι → R) (μ : ι →₀ ℕ) : R :=
  μ.prod fun i n => b i ^ n

def PBasis.IsRestricted (μ : ι →₀ ℕ) : Prop :=
  ∀ i, μ i < p

noncomputable def PBasis.combination (b : ι → R) (a : (ι →₀ ℕ) →₀ R) : R :=
  a.sum fun μ c => c ^ p * PBasis.monomial b μ

def IsPIndependent (b : ι → R) : Prop :=
  ∀ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) →
    PBasis.combination p b a = 0 → a = 0

def IsPGenerating (b : ι → R) : Prop :=
  ∀ x : R, ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
    PBasis.combination p b a = x

structure IsPBasis (b : ι → R) : Prop where
  isPIndependent : IsPIndependent p b
  isPGenerating : IsPGenerating p b

variable {p}

theorem PBasis.monomial_zero (b : ι → R) : PBasis.monomial b 0 = 1 := by
  simp [PBasis.monomial]

theorem PBasis.isRestricted_zero (hp : 0 < p) : PBasis.IsRestricted p (0 : ι →₀ ℕ) :=
  fun _ => hp

theorem PBasis.combination_single (hp : p ≠ 0) (b : ι → R) (μ : ι →₀ ℕ) (c : R) :
    PBasis.combination p b (Finsupp.single μ c) = c ^ p * PBasis.monomial b μ := by
  unfold PBasis.combination
  rw [Finsupp.sum_single_index]
  rw [zero_pow hp, zero_mul]

theorem IsPIndependent.eq_zero_of_pow_eq_zero (hp : p ≠ 0) {b : ι → R}
    (hb : IsPIndependent p b) {x : R} (hx : x ^ p = 0) : x = 0 := by
  have h := hb (Finsupp.single 0 x) (fun μ hμ => by
      rw [Finsupp.mem_support_iff] at hμ
      by_cases h0 : μ = 0
      · rw [h0]; exact PBasis.isRestricted_zero (Nat.pos_of_ne_zero hp)
      · exact absurd (Finsupp.single_eq_of_ne h0) hμ)
    (by rw [PBasis.combination_single hp, PBasis.monomial_zero, mul_one, hx])
  simpa using h

theorem IsPIndependent.isReduced (hp : 2 ≤ p) {b : ι → R} (hb : IsPIndependent p b) :
    IsReduced R := by
  have hp0 : p ≠ 0 := by omega
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have key : ∀ m : ℕ, x ^ (p ^ m) = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro h; simpa using h
    | succ m ih =>
      intro h
      apply ih
      apply hb.eq_zero_of_pow_eq_zero hp0
      rw [← pow_mul, ← pow_succ]
      exact h
  apply key n
  have hle : n ≤ p ^ n := (Nat.lt_pow_self (by omega : 1 < p)).le
  exact pow_eq_zero_of_le hle hn

theorem isPIndependent_of_isEmpty [IsReduced R] [IsEmpty ι] (hp : p ≠ 0) (b : ι → R) :
    IsPIndependent p b := by
  intro a _ h
  have hμ : ∀ μ : ι →₀ ℕ, μ = 0 := fun μ => by ext i; exact isEmptyElim i
  have ha : a = Finsupp.single 0 (a 0) :=
    Finsupp.ext fun μ => by rw [hμ μ]; simp
  rw [ha, PBasis.combination_single hp, PBasis.monomial_zero, mul_one] at h
  have h0 : a 0 = 0 := IsReduced.eq_zero _ ⟨p, h⟩
  rw [ha, h0, Finsupp.single_zero]

theorem isPGenerating_of_isEmpty [IsEmpty ι] (hp : p ≠ 0) (b : ι → R)
    (h : ∀ x : R, ∃ y, y ^ p = x) : IsPGenerating p b := by
  intro x
  obtain ⟨y, rfl⟩ := h x
  refine ⟨Finsupp.single 0 y, fun μ hμ => ?_, ?_⟩
  · have : μ = 0 := by ext i; exact isEmptyElim i
    rw [this]; exact PBasis.isRestricted_zero (Nat.pos_of_ne_zero hp)
  · rw [PBasis.combination_single hp, PBasis.monomial_zero, mul_one]

theorem isPBasis_zmod [Fact p.Prime] : IsPBasis p (isEmptyElim : Empty → ZMod p) :=
  ⟨isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _,
    isPGenerating_of_isEmpty (Fact.out : p.Prime).ne_zero _ fun x => ⟨x, ZMod.pow_card x⟩⟩

theorem IsPIndependent.eq_of_combination_eq [Fact p.Prime] [CharP R p] {b : ι → R}
    (hb : IsPIndependent p b) {a a' : (ι →₀ ℕ) →₀ R}
    (ha : ∀ μ ∈ a.support, PBasis.IsRestricted p μ) (ha' : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ)
    (h : PBasis.combination p b a = PBasis.combination p b a') : a = a' := by
  classical
  have hsub : PBasis.combination p b (a - a') =
      PBasis.combination p b a - PBasis.combination p b a' := by
    unfold PBasis.combination
    apply Finsupp.sum_sub_index
    intro μ c₁ c₂
    rw [sub_pow_char, sub_mul]
  refine sub_eq_zero.mp (hb (a - a') (fun μ hμ => ?_) (by rw [hsub, h, sub_self]))
  rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with hμ' | hμ'
  exacts [ha μ hμ', ha' μ hμ']

end PBasis

section Separable

variable (p : ℕ) {k k' : Type*} [Field k] [Field k']

def IsPSeparable (j : k →+* k') : Prop :=
  ∀ s : Set k, IsPIndependent p (Subtype.val : s → k) → IsPIndependent p (fun x : s => j x)

theorem isPSeparable_id : IsPSeparable p (RingHom.id k) :=
  fun _ h => h

end Separable

end LargeCharacteristic
