import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

theorem mem_adicCompletion_of_mem {a : Ω} (ha : a ∈ R) : a ∈ adicCompletion w R := by
  refine ⟨fun _ => ⟨a, ha⟩, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

theorem add_mem_adicCompletion {f g : Ω} (hf : f ∈ adicCompletion w R) (hg : g ∈ adicCompletion w R) : f + g ∈ adicCompletion w R := by
  obtain ⟨r, hr, hrl⟩ := hf
  obtain ⟨s, hs, hsl⟩ := hg
  refine ⟨fun N => r N + s N, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) + s (N + 1) - (r N + s N) = (r (N + 1) - r N) + (s (N + 1) - s N) := by ring
    rw [this]; exact Ideal.add_mem _ (hr N) (hs N)
  · obtain ⟨N1, h1⟩ := hrl ε hε
    obtain ⟨N2, h2⟩ := hsl ε hε
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : f + g - ((r N + s N : R) : Ω) = (f - r N) + (g - s N) := by push_cast; ring
    rw [e]
    exact w.map_add_lt (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN))

theorem neg_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) : -f ∈ adicCompletion w R := by
  obtain ⟨r, hr, hrl⟩ := hf
  refine ⟨fun N => -r N, fun N => ?_, fun ε hε => ?_⟩
  · have : -r (N + 1) - -r N = -(r (N + 1) - r N) := by ring
    rw [this]; exact neg_mem (hr N)
  · obtain ⟨N1, h1⟩ := hrl ε hε
    refine ⟨N1, fun N hN => ?_⟩
    have e : -f - ((-r N : R) : Ω) = -(f - r N) := by push_cast; ring
    rw [e, Valuation.map_neg]; exact h1 N hN

variable (hw : ∀ x : R, w (x : Ω) ≤ 1)
include hw

theorem valuation_le_one_of_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) : w f ≤ 1 := by
  obtain ⟨r, _, hrl⟩ := hf
  obtain ⟨N, hN⟩ := hrl 1 one_pos
  have e : f = (f - r N) + r N := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le (hN N le_rfl).le (hw _))

theorem mul_mem_adicCompletion {f g : Ω} (hf : f ∈ adicCompletion w R) (hg : g ∈ adicCompletion w R) : f * g ∈ adicCompletion w R := by
  have hf1 := valuation_le_one_of_mem_adicCompletion w R hw hf
  obtain ⟨r, hr, hrl⟩ := hf
  obtain ⟨s, hs, hsl⟩ := hg
  refine ⟨fun N => r N * s N, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) * s (N + 1) - r N * s N =
        r (N + 1) * (s (N + 1) - s N) + (r (N + 1) - r N) * s N := by ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hs N)) (Ideal.mul_mem_right _ _ (hr N))
  · obtain ⟨N1, h1⟩ := hrl ε hε
    obtain ⟨N2, h2⟩ := hsl ε hε
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : f * g - ((r N * s N : R) : Ω) = f * (g - s N) + (f - r N) * s N := by push_cast; ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hf1).trans_lt (h2 N (le_of_max_le_right hN))
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hw _)).trans_lt (h1 N (le_of_max_le_left hN))

def completionSubring : Subring Ω where
  carrier := adicCompletion w R
  zero_mem' := mem_adicCompletion_of_mem w R R.zero_mem
  one_mem' := mem_adicCompletion_of_mem w R R.one_mem
  add_mem' := add_mem_adicCompletion w R
  neg_mem' := neg_mem_adicCompletion w R
  mul_mem' := mul_mem_adicCompletion w R hw

theorem inv_one_add_mul_mem_adicCompletion (hunit : ∀ x : R, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R) {v : Ω} (hv : v ∈ adicCompletion w R)
    (c : R) (hc : w (c : Ω) < 1) : (1 + (c : Ω) * v)⁻¹ ∈ adicCompletion w R ∧ 1 + (c : Ω) * v ≠ 0 := by
  have hvle := valuation_le_one_of_mem_adicCompletion w R hw hv
  have ht : w ((c : Ω) * v) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le hvle).trans_lt hc
  have h1 : w (1 + (c : Ω) * v) = 1 := Valuation.map_one_add_of_lt w ht
  have hne : (1 + (c : Ω) * v) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨?_, hne⟩
  obtain ⟨r, hr, hrl⟩ := hv
  have h1N : ∀ N, w ((1 + c * r N : R) : Ω) = 1 := by
    intro N; push_cast
    refine Valuation.map_one_add_of_lt w ?_
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hw _)).trans_lt hc
  have hneN : ∀ N, (1 + (c : Ω) * (r N : Ω)) ≠ 0 := by
    intro N h; have := h1N N; push_cast at this; rw [h, map_zero] at this; exact zero_ne_one this
  let s : ℕ → R := fun N => ⟨((1 + c * r N : R) : Ω)⁻¹, hunit _ (h1N N)⟩
  have hs : ∀ N, (s N : Ω) = (1 + (c : Ω) * (r N : Ω))⁻¹ := by intro N; simp [s]
  refine ⟨s, fun N => ?_, fun ε hε => ?_⟩
  · have : s (N + 1) - s N = (r (N + 1) - r N) * (-(c * s N * s (N + 1))) := by
      apply Subtype.ext
      push_cast
      rw [hs, hs]
      have a1 := hneN N
      have a2 := hneN (N + 1)
      field_simp
      ring
    rw [this]; exact Ideal.mul_mem_right _ _ (hr N)
  · obtain ⟨N0, hN0⟩ := hrl ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have e : (1 + (c : Ω) * v)⁻¹ - (s N : Ω) =
        (c : Ω) * (v - r N) * (-((1 + (c : Ω) * v)⁻¹ * (1 + (c : Ω) * (r N : Ω))⁻¹)) := by
      rw [hs]
      have a2 := hneN N
      field_simp
      ring
    have h1N' := h1N N
    push_cast at h1N'
    rw [e, map_mul, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, h1, h1N']
    simp only [inv_one, mul_one]
    exact (mul_le_of_le_one_left zero_le (hw c)).trans_lt (hN0 N hN)

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)

include hx0 in
theorem ne_zero_of_isMonomialInCompletion {m : Ω} (hm : IsMonomialInCompletion w R x m) : m ≠ 0 := by
  obtain ⟨e, _, he0, _, a, rfl⟩ := hm
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx0 i))

theorem isMonomialInCompletion_one : IsMonomialInCompletion w R x 1 :=
  ⟨1, mem_adicCompletion_of_mem w R R.one_mem, one_ne_zero, by simpa using mem_adicCompletion_of_mem w R R.one_mem, 0, by simp⟩

include hw hx0 in
theorem isMonomialInCompletion_mul {m m' : Ω} (hm : IsMonomialInCompletion w R x m) (hm' : IsMonomialInCompletion w R x m') : IsMonomialInCompletion w R x (m * m') := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  obtain ⟨e', he', he0', hei', b, rfl⟩ := hm'
  refine ⟨e * e', mul_mem_adicCompletion w R hw he he', mul_ne_zero he0 he0', ?_, a + b, ?_⟩
  · rw [mul_inv]; exact mul_mem_adicCompletion w R hw hei hei'
  · have : ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.add_apply, zpow_add₀ (hx0 i)]
    rw [this]; ring

include hw in
theorem isMonomialInCompletion_unit_mul {m u : Ω} (hm : IsMonomialInCompletion w R x m) (hu : u ∈ adicCompletion w R) (hu0 : u ≠ 0)
    (hui : u⁻¹ ∈ adicCompletion w R) : IsMonomialInCompletion w R x (u * m) := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨u * e, mul_mem_adicCompletion w R hw hu he, mul_ne_zero hu0 he0, ?_, a, by ring⟩
  rw [mul_inv]; exact mul_mem_adicCompletion w R hw hui hei

include hw hx0 in
theorem exists_pow_prod_div_mem_adicCompletion (hxR : ∀ i, x i ∈ R) {g : Ω} (hg : IsMonomialInCompletion w R x g) :
    ∃ k : ℕ, (∏ i, x i) ^ k / g ∈ adicCompletion w R := by
  obtain ⟨e, he, he0, hei, c, rfl⟩ := hg
  refine ⟨∑ i, (c i).toNat, ?_⟩
  set k := ∑ i, (c i).toNat
  have hck : ∀ i, c i ≤ (k : ℤ) := by
    intro i
    have h1 : (c i).toNat ≤ k := Finset.single_le_sum (f := fun i => (c i).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (c i)
    omega
  have hg0 : e * ∏ i, x i ^ c i ≠ 0 :=
    mul_ne_zero he0 (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx0 i))
  have key : (∏ i, x i) ^ k / (e * ∏ i, x i ^ c i) = e⁻¹ * ∏ i, x i ^ ((k : ℤ) - c i).toNat := by
    rw [div_eq_iff hg0]
    have : (∏ i, x i) ^ k = ∏ i, (x i ^ c i * x i ^ ((k : ℤ) - c i).toNat) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast (x i) (((k : ℤ) - c i).toNat), ← zpow_add₀ (hx0 i), ← zpow_natCast]
      congr 1
      have := hck i
      omega
    rw [this, Finset.prod_mul_distrib]
    field_simp
  rw [key]
  let H := completionSubring w R hw
  show _ ∈ H
  refine H.mul_mem hei (H.prod_mem fun i _ => H.pow_mem ?_ _)
  exact mem_adicCompletion_of_mem w R (hxR i)

end

theorem div_sub_div_mul_one_add_div_pow_eq {Ω : Type u} [Field Ω] (f g μ s v q : Ω) (j k : ℕ) (hg : g ≠ 0) (hμ : μ ≠ 0)
    (hq : q = μ ^ k / g) (hε : 1 + μ ^ (j + 1) * v ≠ 0) :
    (f / g - (f - μ ^ (j + k + 1) * s) / (g * (1 + μ ^ (j + 1) * v))) / μ ^ j =
      μ * ((f / g) * v + q * s) * (1 + μ ^ (j + 1) * v)⁻¹ := by
  subst hq; field_simp; ring

theorem mul_one_add_pow_mul_neg_div_eq_sub {Ω : Type u} [Field Ω] (g μ h : Ω) (j k : ℕ) (hg : g ≠ 0) :
    g * (1 + μ ^ (j + 1) * (-(h * (μ ^ k / g)))) = g - μ ^ (j + k + 1) * h := by
  field_simp; ring

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0) (A : Subring Ω) (hA : (A : Set Ω) ⊆ adicCompletion w R)

include hA in
theorem mem_monomialFractionClosure_of_mem {a : Ω} (ha : a ∈ A) : a ∈ monomialFractionClosure w (A : Set Ω) R x := by
  simp only [monomialFractionClosure, Set.mem_ofPred_eq]
  refine ⟨hA ha, fun j => ⟨a, ha, 1, A.one_mem, isMonomialInCompletion_one w R x, by simpa using hA ha, ?_⟩⟩
  rw [div_one, sub_self, zero_div]; exact mem_adicCompletion_of_mem w R R.zero_mem

include hw hx0 in
theorem add_mem_monomialFractionClosure {f f' : Ω} (hf : f ∈ monomialFractionClosure w (A : Set Ω) R x) (hf' : f' ∈ monomialFractionClosure w (A : Set Ω) R x) :
    f + f' ∈ monomialFractionClosure w (A : Set Ω) R x := by
  let H := completionSubring w R hw
  simp only [monomialFractionClosure, Set.mem_ofPred_eq] at *
  refine ⟨H.add_mem hf.1 hf'.1, fun j => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, hq, hs⟩ := hf.2 j
  obtain ⟨a', ha', m', hm', hmm', hq', hs'⟩ := hf'.2 j
  have hm0 := ne_zero_of_isMonomialInCompletion w R x hx0 hmm
  have hm0' := ne_zero_of_isMonomialInCompletion w R x hx0 hmm'
  have e : (a * m' + a' * m) / (m * m') = a / m + a' / m' := by rw [div_add_div _ _ hm0 hm0']; ring
  refine ⟨a * m' + a' * m, A.add_mem (A.mul_mem ha hm') (A.mul_mem ha' hm), m * m', A.mul_mem hm hm',
    isMonomialInCompletion_mul w R hw x hx0 hmm hmm', ?_, ?_⟩
  · rw [e]; exact H.add_mem hq hq'
  · rw [e]
    have : (f + f' - (a / m + a' / m')) / (∏ i, x i) ^ j =
        (f - a / m) / (∏ i, x i) ^ j + (f' - a' / m') / (∏ i, x i) ^ j := by ring
    rw [this]; exact H.add_mem hs hs'

include hw hx0 in
theorem mul_mem_monomialFractionClosure {f f' : Ω} (hf : f ∈ monomialFractionClosure w (A : Set Ω) R x) (hf' : f' ∈ monomialFractionClosure w (A : Set Ω) R x) :
    f * f' ∈ monomialFractionClosure w (A : Set Ω) R x := by
  let H := completionSubring w R hw
  simp only [monomialFractionClosure, Set.mem_ofPred_eq] at *
  refine ⟨H.mul_mem hf.1 hf'.1, fun j => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, hq, hs⟩ := hf.2 j
  obtain ⟨a', ha', m', hm', hmm', hq', hs'⟩ := hf'.2 j
  have e : (a * a') / (m * m') = (a / m) * (a' / m') := mul_div_mul_comm _ _ _ _
  refine ⟨a * a', A.mul_mem ha ha', m * m', A.mul_mem hm hm', isMonomialInCompletion_mul w R hw x hx0 hmm hmm', ?_, ?_⟩
  · rw [e]; exact H.mul_mem hq hq'
  · rw [e]
    have : (f * f' - (a / m) * (a' / m')) / (∏ i, x i) ^ j =
        f * ((f' - a' / m') / (∏ i, x i) ^ j) + ((f - a / m) / (∏ i, x i) ^ j) * (a' / m') := by ring
    rw [this]; exact H.add_mem (H.mul_mem hf.1 hs') (H.mul_mem hs hq')

include hw in
theorem neg_mem_monomialFractionClosure {f : Ω} (hf : f ∈ monomialFractionClosure w (A : Set Ω) R x) : -f ∈ monomialFractionClosure w (A : Set Ω) R x := by
  let H := completionSubring w R hw
  simp only [monomialFractionClosure, Set.mem_ofPred_eq] at *
  refine ⟨H.neg_mem hf.1, fun j => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, hq, hs⟩ := hf.2 j
  refine ⟨-a, A.neg_mem ha, m, hm, hmm, ?_, ?_⟩
  · rw [neg_div]; exact H.neg_mem hq
  · have : (-f - -a / m) / (∏ i, x i) ^ j = -((f - a / m) / (∏ i, x i) ^ j) := by ring
    rw [this]; exact H.neg_mem hs

include hw hx0 hA in
theorem exists_subring_eq_monomialFractionClosure : ∃ D : Subring Ω, (D : Set Ω) = monomialFractionClosure w (A : Set Ω) R x ∧ A ≤ D :=
  ⟨{ carrier := monomialFractionClosure w (A : Set Ω) R x
     zero_mem' := mem_monomialFractionClosure_of_mem w R x A hA A.zero_mem
     one_mem' := mem_monomialFractionClosure_of_mem w R x A hA A.one_mem
     add_mem' := add_mem_monomialFractionClosure w R hw x hx0 A
     mul_mem' := mul_mem_monomialFractionClosure w R hw x hx0 A
     neg_mem' := neg_mem_monomialFractionClosure w R hw x A }, rfl, fun _ ha => mem_monomialFractionClosure_of_mem w R x A hA ha⟩

theorem mem_monomialFractionClosure_of_approx {f : Ω} {g : ℕ → Ω} (hf : f ∈ adicCompletion w R) (hg : ∀ j, g j ∈ monomialFractionClosure w (A : Set Ω) R x)
    (hfg : ∀ j, (f - g j) / (∏ i, x i) ^ j ∈ adicCompletion w R) : f ∈ monomialFractionClosure w (A : Set Ω) R x := by
  simp only [monomialFractionClosure, Set.mem_ofPred_eq] at *
  refine ⟨hf, fun j => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, hq, hs⟩ := (hg j).2 j
  refine ⟨a, ha, m, hm, hmm, hq, ?_⟩
  have : (f - a / m) / (∏ i, x i) ^ j = (f - g j) / (∏ i, x i) ^ j + (g j - a / m) / (∏ i, x i) ^ j := by ring
  rw [this]; exact add_mem_adicCompletion w R (hfg j) hs

include hw hx0 in
theorem div_mem_monomialFractionClosure (hunit : ∀ y : R, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ R) (hxR : ∀ i, x i ∈ R)
    (hμ : w (∏ i, x i) < 1) {f g : Ω} (hf : f ∈ monomialFractionClosure w (A : Set Ω) R x)
    (hg : g ∈ monomialFractionClosure w (A : Set Ω) R x) (hgm : IsMonomialInCompletion w R x g) (hfg : f / g ∈ adicCompletion w R) :
    f / g ∈ monomialFractionClosure w (A : Set Ω) R x := by
  let H := completionSubring w R hw
  have hμR : (∏ i, x i) ∈ R := R.prod_mem fun i _ => hxR i
  have hμ0 : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
  have hg0 : g ≠ 0 := ne_zero_of_isMonomialInCompletion w R x hx0 hgm
  obtain ⟨k, hk⟩ := exists_pow_prod_div_mem_adicCompletion w R hw x hx0 hxR hgm
  simp only [monomialFractionClosure, Set.mem_ofPred_eq] at hf hg ⊢
  refine ⟨hfg, fun j => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, -, hs⟩ := hf.2 (j + k + 1)
  obtain ⟨a', ha', m', hm', hmm', -, hh⟩ := hg.2 (j + k + 1)
  set μ := ∏ i, x i with hμdef
  obtain ⟨q, hqd⟩ : ∃ q, q = μ ^ k / g := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = (f - a / m) / μ ^ (j + k + 1) := ⟨_, rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h, h = (g - a' / m') / μ ^ (j + k + 1) := ⟨_, rfl⟩
  rw [← hqd] at hk
  rw [← hsd] at hs
  rw [← hhd] at hh
  have hvH : -(h * q) ∈ H := H.neg_mem (H.mul_mem hh hk)
  let c : R := ⟨μ ^ (j + 1), R.pow_mem hμR _⟩
  have hc : w (c : Ω) < 1 := by
    show w (μ ^ (j + 1)) < 1
    rw [map_pow]; exact pow_lt_one₀ zero_le hμ (Nat.succ_ne_zero _)
  obtain ⟨hεi, hε0⟩ := inv_one_add_mul_mem_adicCompletion w R hw hunit hvH c hc
  have hcc : (c : Ω) = μ ^ (j + 1) := rfl
  rw [hcc] at hεi hε0
  have hεH : 1 + μ ^ (j + 1) * -(h * q) ∈ H :=
    H.add_mem H.one_mem (H.mul_mem (H.pow_mem (mem_adicCompletion_of_mem w R hμR) _) hvH)
  have hm0 := ne_zero_of_isMonomialInCompletion w R x hx0 hmm
  have hm0' := ne_zero_of_isMonomialInCompletion w R x hx0 hmm'
  have hF : a / m = f - μ ^ (j + k + 1) * s := by
    rw [hsd]; field_simp; ring
  have hG : a' / m' = g * (1 + μ ^ (j + 1) * -(h * q)) := by
    rw [hqd, mul_one_add_pow_mul_neg_div_eq_sub g μ h j k hg0, hhd]; field_simp; ring
  have ha'eq : a' = (1 + μ ^ (j + 1) * -(h * q)) * (m' * g) := by
    rw [div_eq_iff hm0'] at hG; rw [hG]; ring
  have hmono : IsMonomialInCompletion w R x a' := by
    rw [ha'eq]; exact isMonomialInCompletion_unit_mul w R hw x (isMonomialInCompletion_mul w R hw x hx0 hmm' hgm) hεH hε0 hεi
  have e2 : a * m' / (m * a') = (a / m) / (a' / m') := by
    rw [div_div_div_eq]
  have key : (f / g - a * m' / (m * a')) / μ ^ j = μ * ((f / g) * -(h * q) + q * s) *
      (1 + μ ^ (j + 1) * -(h * q))⁻¹ := by
    rw [e2, hF, hG]; exact div_sub_div_mul_one_add_div_pow_eq f g μ s _ q j k hg0 hμ0 hqd hε0
  have keyH : (f / g - a * m' / (m * a')) / μ ^ j ∈ H :=
    key ▸ H.mul_mem (H.mul_mem (mem_adicCompletion_of_mem w R hμR) (H.add_mem (H.mul_mem hfg hvH) (H.mul_mem hk hs))) hεi
  refine ⟨a * m', A.mul_mem ha hm', m * a', A.mul_mem hm ha', isMonomialInCompletion_mul w R hw x hx0 hmm hmono, ?_, keyH⟩
  have e3 : a * m' / (m * a') = f / g - μ ^ j * ((f / g - a * m' / (m * a')) / μ ^ j) := by
    field_simp; ring
  rw [e3]
  exact H.sub_mem hfg (H.mul_mem (H.pow_mem (mem_adicCompletion_of_mem w R hμR) _) keyH)

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω}

theorem regularLocalChartData_valuation_le_one (d : RegularLocalChartData p w κ τ) : ∀ y : d.R.toSubring, w (y : Ω) ≤ 1 :=
  fun y => (d.dom ⟨y, y.2⟩).1

theorem regularLocalChartData_boundaryCoord_ne_zero (d : RegularLocalChartData p w κ τ) : ∀ i, ((d.x i : d.R) : Ω) ≠ 0 := d.val.1

theorem regularLocalChartData_boundaryCoord_mem (d : RegularLocalChartData p w κ τ) : ∀ i, ((d.x i : d.R) : Ω) ∈ d.R.toSubring := fun i => (d.x i).2

theorem regularLocalChartData_inv_mem_of_valuation_eq_one (d : RegularLocalChartData p w κ τ) :
    ∀ y : d.R.toSubring, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ d.R.toSubring := by
  intro y hy
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  let z : d.R := ⟨y, y.2⟩
  have hzy : ((z : d.R) : Ω) = y := rfl
  have hz : z ∉ IsLocalRing.maximalIdeal d.R := fun h => by
    have := (d.dom z).2.1 h
    rw [hzy, hy] at this
    exact lt_irrefl _ this
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hz
  have h1 : (((u : d.R) : Ω)) * (((u⁻¹ : d.Rˣ) : d.R) : Ω) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  rw [hu, hzy] at h1
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (((u⁻¹ : d.Rˣ) : d.R)).2

theorem regularLocalChartData_valuation_prod_lt_one (d : RegularLocalChartData p w κ τ) : w (∏ i, ((d.x i : d.R) : Ω)) < 1 := by
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  let i0 : Fin d.r := ⟨0, d.rpos⟩
  have hmem : d.x i0 ∈ IsLocalRing.maximalIdeal d.R := by
    rw [← d.rsp.1]
    exact Ideal.subset_span ⟨Fin.castAdd d.c i0, Fin.append_left _ _ _⟩
  have hprod : (∏ i, d.x i) ∈ IsLocalRing.maximalIdeal d.R := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    exact Ideal.mul_mem_right _ _ hmem
  have := (d.dom (∏ i, d.x i)).2.1 hprod
  have e : (((∏ i, d.x i : d.R)) : Ω) = ∏ i, ((d.x i : d.R) : Ω) := by push_cast; rfl
  rwa [e] at this

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

theorem divMonomialMemClosure (p : ℕ) [Fact p.Prime] : DivMonomialMemClosure.{u} p := by
  intro Ω _ _ w _ κ n τ d A _ f g hf hg hgm hfg
  exact div_mem_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) A (regularLocalChartData_inv_mem_of_valuation_eq_one d) (regularLocalChartData_boundaryCoord_mem d) (regularLocalChartData_valuation_prod_lt_one d) hf hg hgm hfg

theorem existsSubringClosure (p : ℕ) [Fact p.Prime] : ExistsSubringClosure.{u} p := by
  intro Ω _ _ w _ κ n τ d A hA
  exact exists_subring_eq_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) A hA

theorem closureIsAdicallyClosed (p : ℕ) [Fact p.Prime] : ClosureIsAdicallyClosed.{u} p := by
  intro Ω _ _ w _ κ n τ d A _ f g hf hg hfg
  exact mem_monomialFractionClosure_of_approx w d.R.toSubring _ A hf hg hfg

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
