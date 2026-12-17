import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.SubmodulePowers.AbsorptionByPowers
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma natCast_le_one (m : ℕ) : (m : Submodule A K) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private def IsAbsorbedByPowers (P N a : Submodule A K) : Prop := ∃ n : ℕ, ∀ k : ℕ, a ^ n * N ^ k ≤ P * N ^ (n + k)

private lemma isAbsorbedByPowers_bot (P N : Submodule A K) : IsAbsorbedByPowers P N ⊥ :=
  ⟨1, fun k => by rw [pow_one, Submodule.bot_mul]; exact bot_le⟩

private lemma isAbsorbedByPowers_span_singleton {P N : Submodule A K} {d : K} {L : ℕ} (hd : d ^ L ∈ P * N ^ L) :
    IsAbsorbedByPowers P N (Submodule.span A {d}) := by
  refine ⟨L, fun k => ?_⟩
  rw [Submodule.span_pow, Set.singleton_pow, pow_add, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact hd

private lemma isAbsorbedByPowers_sup {P N a b : Submodule A K} (ha : a ≤ N) (hb : b ≤ N) (hga : IsAbsorbedByPowers P N a)
    (hgb : IsAbsorbedByPowers P N b) : IsAbsorbedByPowers P N (a ⊔ b) := by
  obtain ⟨n₁, h₁⟩ := hga
  obtain ⟨n₂, h₂⟩ := hgb
  refine ⟨n₁ + n₂, fun k => ?_⟩
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul]
  refine Finset.sum_induction _ (· ≤ P * N ^ (n₁ + n₂ + k))
    (fun x y hx hy => by rw [Submodule.add_eq_sup]; exact sup_le hx hy) bot_le fun i hi => ?_
  have hi' : i ≤ n₁ + n₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : a ^ i * b ^ (n₁ + n₂ - i) * ((n₁ + n₂).choose i : Submodule A K) * N ^ k ≤
      a ^ i * b ^ (n₁ + n₂ - i) * N ^ k := by
    calc a ^ i * b ^ (n₁ + n₂ - i) * ((n₁ + n₂).choose i : Submodule A K) * N ^ k
        ≤ a ^ i * b ^ (n₁ + n₂ - i) * 1 * N ^ k :=
          mul_le_mul' (mul_le_mul' le_rfl (natCast_le_one _)) le_rfl
      _ = _ := by rw [mul_one]
  refine hc.trans ?_
  rcases le_or_gt n₁ i with hle | hlt
  · have e1 : a ^ i * b ^ (n₁ + n₂ - i) * N ^ k =
        a ^ n₁ * (a ^ (i - n₁) * b ^ (n₁ + n₂ - i) * N ^ k) := by
      rw [show i = n₁ + (i - n₁) by omega, pow_add, Nat.add_sub_cancel_left]; ring
    have e2 : a ^ (i - n₁) * b ^ (n₁ + n₂ - i) * N ^ k ≤ N ^ (i - n₁ + (n₁ + n₂ - i) + k) := by
      rw [pow_add, pow_add]
      exact mul_le_mul' (mul_le_mul' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le ha _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le hb _)) le_rfl
    rw [e1]
    refine (mul_le_mul' le_rfl e2).trans ((h₁ _).trans ?_)
    rw [show n₁ + (i - n₁ + (n₁ + n₂ - i) + k) = n₁ + n₂ + k by omega]
  · have e1 : a ^ i * b ^ (n₁ + n₂ - i) * N ^ k = b ^ n₂ * (a ^ i * b ^ (n₁ - i) * N ^ k) := by
      rw [show n₁ + n₂ - i = n₂ + (n₁ - i) by omega, pow_add]; ring
    have e2 : a ^ i * b ^ (n₁ - i) * N ^ k ≤ N ^ (i + (n₁ - i) + k) := by
      rw [pow_add, pow_add]
      exact mul_le_mul' (mul_le_mul' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le ha _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le hb _)) le_rfl
    rw [e1]
    refine (mul_le_mul' le_rfl e2).trans ((h₂ _).trans ?_)
    rw [show n₂ + (i + (n₁ - i) + k) = n₁ + n₂ + k by omega]

private lemma isAbsorbedByPowers_span (P N : Submodule A K) (s : Finset K) (hsN : ∀ d ∈ s, d ∈ N)
    (h : ∀ d ∈ s, ∃ L : ℕ, d ^ L ∈ P * N ^ L) : IsAbsorbedByPowers P N (Submodule.span A (s : Set K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Submodule.span_empty]; exact isAbsorbedByPowers_bot P N
  | insert d s hds ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    have hd := h d (Finset.mem_insert_self d s)
    refine isAbsorbedByPowers_sup
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hsN d (Finset.mem_insert_self d s)))
      ((Submodule.span_le).2 fun x hx => hsN x (Finset.mem_insert_of_mem hx)) ?_
      (ih (fun x hx => hsN x (Finset.mem_insert_of_mem hx))
        fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact hd.elim fun L hL => isAbsorbedByPowers_span_singleton hL

private lemma ofIdeal_mul_le_smul (P : Ideal A) (X : Submodule A K) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal P * X ≤ P • X := by
  rw [Submodule.mul_le]
  intro m hm n hn
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hm
  rw [Algebra.linearMap_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul hp hn

theorem _root_.Desingularization.FunctorialResolution.SubmodulePowers.exists_sub_one_mem_smul_pow_eq_zero (P : Ideal A) (N : Submodule A K) (hN : N.FG) (s : Finset K)
    (hs : Submodule.span A (s : Set K) = N) (h : ∀ d ∈ s, ∃ L : ℕ, d ^ L ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal P * N ^ L) :
    ∃ (n : ℕ) (r : A), r - 1 ∈ P ∧ ∀ y ∈ N ^ n, r • y = 0 := by
  have hsN : ∀ d ∈ s, d ∈ N := fun d hd => hs ▸ Submodule.subset_span hd
  obtain ⟨n, hn⟩ := isAbsorbedByPowers_span (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal P) N s hsN h
  have hle : N ^ n ≤ P • N ^ n := by
    have := hn 0
    rw [hs, pow_zero, mul_one, add_zero] at this
    exact this.trans (ofIdeal_mul_le_smul P _)
  obtain ⟨r, hr1, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P (N ^ n) (hN.pow n) hle
  exact ⟨n, r, hr1, hr0⟩

end

end Desingularization.FunctorialResolution.SubmodulePowers.AbsorptionByPowers
