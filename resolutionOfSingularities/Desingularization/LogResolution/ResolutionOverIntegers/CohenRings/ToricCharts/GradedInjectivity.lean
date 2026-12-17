import Mathlib

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing

section
variable {O : Type u} [CommRing O] {M : Type v} [AddCommMonoid M]

def degreeGeIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) (s : ℕ) : Ideal O :=
  Ideal.span {x | ∃ q : M, s ≤ lam q ∧ x = χ (Multiplicative.ofAdd q)}

def nonzeroMonomialIdeal (χ : Multiplicative M →* O) : Ideal O :=
  Ideal.span {x | ∃ q : M, q ≠ 0 ∧ x = χ (Multiplicative.ofAdd q)}

noncomputable def monomialSum (χ : Multiplicative M →* O) (c : M →₀ O) : O := c.sum (fun q a => a * χ (Multiplicative.ofAdd q))

def IsGradedInjectiveOn (χ : Multiplicative M →* O) (lam : M →+ ℕ) (E : Set M) : Prop :=
  ∀ (s : ℕ) (c : M →₀ O), (∀ q ∈ c.support, lam q = s ∧ q ∈ E) → monomialSum χ c ∈ degreeGeIdeal χ lam (s + 1) →
    ∀ q, c q ∈ nonzeroMonomialIdeal χ

theorem monomial_mem_degreeGeIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) {s : ℕ} {q : M} (h : s ≤ lam q) :
    χ (Multiplicative.ofAdd q) ∈ degreeGeIdeal χ lam s := Ideal.subset_span ⟨q, h, rfl⟩

theorem degreeGeIdeal_le_of_le (χ : Multiplicative M →* O) (lam : M →+ ℕ) {s t : ℕ} (h : s ≤ t) :
    degreeGeIdeal χ lam t ≤ degreeGeIdeal χ lam s :=
  Ideal.span_mono fun _ ⟨q, hq, e⟩ => ⟨q, h.trans hq, e⟩

theorem degreeGeIdeal_zero (χ : Multiplicative M →* O) (lam : M →+ ℕ) : degreeGeIdeal χ lam 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (by simpa using monomial_mem_degreeGeIdeal χ lam (q := 0) (Nat.zero_le _))

theorem monomialSum_mem_degreeGeIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) {s : ℕ} (c : M →₀ O)
    (h : ∀ q ∈ c.support, s ≤ lam q) : monomialSum χ c ∈ degreeGeIdeal χ lam s :=
  Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (monomial_mem_degreeGeIdeal χ lam (h q hq))

theorem monomialSum_add (χ : Multiplicative M →* O) (c d : M →₀ O) : monomialSum χ (c + d) = monomialSum χ c + monomialSum χ d := by
  unfold monomialSum; rw [Finsupp.sum_add_index'] <;> intros <;> ring

theorem monomialSum_smul (χ : Multiplicative M →* O) (a : O) (c : M →₀ O) : monomialSum χ (a • c) = a * monomialSum χ c := by
  unfold monomialSum; rw [Finsupp.sum_smul_index'] <;> simp [Finsupp.mul_sum, mul_assoc]

theorem monomialSum_single (χ : Multiplicative M →* O) (q : M) (a : O) :
    monomialSum χ (Finsupp.single q a) = a * χ (Multiplicative.ofAdd q) := by
  unfold monomialSum; simp

theorem nonzeroMonomialIdeal_mul_degreeGeIdeal_le_succ (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0) (s : ℕ) :
    nonzeroMonomialIdeal χ * degreeGeIdeal χ lam s ≤ degreeGeIdeal χ lam (s + 1) := by
  unfold nonzeroMonomialIdeal degreeGeIdeal
  rw [Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨q + q', ?_, by rw [ofAdd_add, map_mul]⟩
  have : lam q ≠ 0 := fun h => hq (hlam q h)
  rw [map_add]; omega

theorem exists_monomialSum_sub_mem_degreeGeIdeal_succ (χ : Multiplicative M →* O) (lam : M →+ ℕ) (s : ℕ) {x : O} (hx : x ∈ degreeGeIdeal χ lam s) :
    ∃ c : M →₀ O, (∀ q ∈ c.support, lam q = s) ∧ x - monomialSum χ c ∈ degreeGeIdeal χ lam (s + 1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    rcases eq_or_lt_of_le hq with h | h
    · refine ⟨Finsupp.single q 1, fun q' hq' => ?_, ?_⟩
      · have := Finsupp.support_single_subset hq'
        rw [Finset.mem_singleton] at this
        rw [this]; exact h.symm
      · rw [monomialSum_single, one_mul, sub_self]; exact Ideal.zero_mem _
    · exact ⟨0, by simp, by simpa [monomialSum] using monomial_mem_degreeGeIdeal χ lam (Nat.succ_le_of_lt h)⟩
  | zero => exact ⟨0, by simp, by simp [monomialSum]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨d, hd, hyd⟩ := hy
    refine ⟨c + d, fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
      exacts [hc q h, hd q h]
    · rw [monomialSum_add]
      have := Ideal.add_mem _ hxc hyd
      rwa [show x - monomialSum χ c + (y - monomialSum χ d) = x + y - (monomialSum χ c + monomialSum χ d) by ring] at this
  | smul a x _ hx =>
    obtain ⟨c, hc, hxc⟩ := hx
    refine ⟨a • c, fun q hq => hc q (Finsupp.support_smul hq), ?_⟩
    rw [monomialSum_smul, smul_eq_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hxc

end

section
variable {M : Type v} [AddCommMonoid M]

theorem map_degreeGeIdeal_le {A' A : Type*} [CommRing A'] [CommRing A] (φ : A' →+* A) (χ' : Multiplicative M →* A')
    (lam : M →+ ℕ) (s : ℕ) : Ideal.map φ (degreeGeIdeal χ' lam s) ≤ degreeGeIdeal (φ.toMonoidHom.comp χ') lam s := by
  rw [degreeGeIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact monomial_mem_degreeGeIdeal _ lam hq

theorem map_monomialSum {A' A : Type*} [CommRing A'] [CommRing A] (φ : A' →+* A) (χ' : Multiplicative M →* A')
    (c : M →₀ A') : φ (monomialSum χ' c) = monomialSum (φ.toMonoidHom.comp χ') (c.mapRange φ (map_zero φ)) := by
  unfold monomialSum
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _), map_finsuppSum]
  unfold Finsupp.sum
  exact Finset.sum_congr rfl fun q _ => map_mul φ _ _

theorem exists_degreeGeIdeal_mul_le_nonzeroMonomialIdeal_pow {A : Type u} [CommRing A] [AddMonoid.FG M] (χ : Multiplicative M →* A) (lam : M →+ ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ k, degreeGeIdeal χ lam (L * k) ≤ nonzeroMonomialIdeal χ ^ k := by
  classical
  obtain ⟨G, hG, -⟩ := (AddMonoid.FG.fg_top : (⊤ : AddSubmonoid M).FG).exists_minimal_closure_eq
  refine ⟨1 + ∑ g ∈ G, lam g, by omega, fun k => ?_⟩
  set L := 1 + ∑ g ∈ G, lam g
  have key : ∀ q : M, ∃ n : ℕ, lam q ≤ L * n ∧ χ (Multiplicative.ofAdd q) ∈ nonzeroMonomialIdeal χ ^ n := by
    intro q
    have hq : q ∈ AddSubmonoid.closure (G : Set M) := hG ▸ AddSubmonoid.mem_top q
    induction hq using AddSubmonoid.closure_induction with
    | mem g hg =>
      by_cases h0 : g = 0
      · exact ⟨0, by simp [h0], by simp [h0]⟩
      · refine ⟨1, ?_, by rw [pow_one]; exact Ideal.subset_span ⟨g, h0, rfl⟩⟩
        have := Finset.single_le_sum (f := fun g => lam g) (fun _ _ => Nat.zero_le _) (Finset.mem_coe.mp hg)
        omega
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn, hna⟩ := ha
      obtain ⟨m, hm, hmb⟩ := hb
      refine ⟨n + m, by rw [map_add, mul_add]; omega, ?_⟩
      rw [ofAdd_add, map_mul, pow_add]; exact Ideal.mul_mem_mul hna hmb
  rw [degreeGeIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨n, hn, hqn⟩ := key q
  have : k ≤ n := by
    by_contra h; push Not at h
    have := Nat.mul_lt_mul_of_pos_left h (show 0 < L by omega); omega
  exact Ideal.pow_le_pow_right this hqn

theorem injective_of_isGradedInjectiveOn_of_isLocalRing {A' : Type u} {A : Type*} [CommRing A'] [CommRing A] [IsLocalRing A'] [IsNoetherianRing A']
    [AddMonoid.FG M] (φ : A' →+* A) (χ' : Multiplicative M →* A') (lam : M →+ ℕ)
    (hlam : ∀ q, lam q = 0 → q = 0) (E : Set M) (hE : ∀ q, q ∉ E → χ' (Multiplicative.ofAdd q) = 0)
    (haa : nonzeroMonomialIdeal χ' ≤ maximalIdeal A') (hbar : ∀ a, φ a ∈ nonzeroMonomialIdeal (φ.toMonoidHom.comp χ') → a ∈ nonzeroMonomialIdeal χ')
    (hgr : IsGradedInjectiveOn (φ.toMonoidHom.comp χ') lam E) : Function.Injective φ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  have step : ∀ s, x ∈ degreeGeIdeal χ' lam s := by
    intro s
    induction s with
    | zero => rw [degreeGeIdeal_zero]; exact Submodule.mem_top
    | succ s ih =>
      obtain ⟨c, hc, hxc⟩ := exists_monomialSum_sub_mem_degreeGeIdeal_succ χ' lam s ih
      set c' := c.filter (· ∈ E)
      have hcc : monomialSum χ' c = monomialSum χ' c' := by
        conv_lhs => rw [← Finsupp.filter_add_filter_not c (· ∈ E)]
        rw [monomialSum_add]
        have : monomialSum χ' (c.filter (fun q => ¬ q ∈ E)) = 0 := by
          unfold monomialSum
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [Finsupp.support_filter, Finset.mem_filter] at hq
          show _ * χ' (Multiplicative.ofAdd q) = 0
          rw [hE q hq.2, mul_zero]
        rw [this, add_zero]
      rw [hcc] at hxc
      have hc' : ∀ q ∈ c'.support, lam q = s ∧ q ∈ E := by
        intro q hq
        rw [Finsupp.support_filter, Finset.mem_filter] at hq
        exact ⟨hc q hq.1, hq.2⟩
      have him : monomialSum (φ.toMonoidHom.comp χ') (c'.mapRange φ (map_zero φ)) ∈
          degreeGeIdeal (φ.toMonoidHom.comp χ') lam (s + 1) := by
        have h1 := map_degreeGeIdeal_le φ χ' lam (s + 1) (Ideal.mem_map_of_mem φ hxc)
        rw [map_sub, hx, zero_sub, map_monomialSum, neg_mem_iff] at h1
        exact h1
      have hco := hgr s _ (fun q hq => hc' q (Finsupp.support_mapRange hq)) him
      have hca : ∀ q, c' q ∈ nonzeroMonomialIdeal χ' := fun q => hbar _ (by simpa using hco q)
      have hsum : monomialSum χ' c' ∈ degreeGeIdeal χ' lam (s + 1) := by
        refine Ideal.sum_mem _ fun q hq => nonzeroMonomialIdeal_mul_degreeGeIdeal_le_succ χ' lam hlam s
          (Ideal.mul_mem_mul (hca q) (monomial_mem_degreeGeIdeal χ' lam (hc' q hq).1.ge))
      have := Ideal.add_mem _ hxc hsum
      rwa [sub_add_cancel] at this
  obtain ⟨L, hL, hLk⟩ := exists_degreeGeIdeal_mul_le_nonzeroMonomialIdeal_pow χ' lam
  have hm : ∀ k, x ∈ maximalIdeal A' ^ k := fun k =>
    Ideal.pow_right_mono haa k (hLk k (step (L * k)))
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A') Ideal.IsPrime.ne_top'
  rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
  exact hm

end

end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
