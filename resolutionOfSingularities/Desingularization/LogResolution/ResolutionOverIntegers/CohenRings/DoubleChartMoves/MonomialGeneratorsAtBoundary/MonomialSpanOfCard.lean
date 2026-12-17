import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedMonomialNakayama

open DirectSum

variable {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

theorem eq_zero_of_mem_of_mem_of_ne {y : A} {i j : ℤ} (hi : y ∈ 𝒜 i) (hj : y ∈ 𝒜 j) (h : i ≠ j) : y = 0 := by
  rw [← decompose_of_mem_same 𝒜 hj]; exact decompose_of_mem_ne 𝒜 hi h

theorem inv_mem_neg {ν : Aˣ} {d : ℤ} (hν : (ν : A) ∈ 𝒜 d) : ((ν⁻¹ : Aˣ) : A) ∈ 𝒜 (-d) := by
  have h1 : (ν : A) * (decompose 𝒜 ((ν⁻¹ : Aˣ) : A) (-d) : A) = 1 := by
    have := coe_decompose_mul_add_of_left_mem 𝒜 (j := -d) (b := ((ν⁻¹ : Aˣ) : A)) hν
    rw [add_neg_cancel, Units.mul_inv, decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at this
    exact this.symm
  have h2 : ((ν⁻¹ : Aˣ) : A) = (decompose 𝒜 ((ν⁻¹ : Aˣ) : A) (-d) : A) := by
    calc ((ν⁻¹ : Aˣ) : A) = ((ν⁻¹ : Aˣ) : A) * ((ν : A) * (decompose 𝒜 ((ν⁻¹ : Aˣ) : A) (-d) : A)) := by
          rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [h2]; exact SetLike.coe_mem _

theorem units_zpow_mem {ν : Aˣ} {d : ℤ} (hν : (ν : A) ∈ 𝒜 d) (k : ℤ) : ((ν ^ k : Aˣ) : A) ∈ 𝒜 (k * d) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    have := SetLike.pow_mem_graded n hν
    rwa [nsmul_eq_mul] at this
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have := SetLike.pow_mem_graded n (inv_mem_neg 𝒜 hν)
    rw [nsmul_eq_mul] at this
    convert this using 2; ring

theorem exists_multiset_prod_mem {X : Finset A} (hX : ∀ x ∈ X, ∃ i, x ∈ 𝒜 i) (s : Multiset A) (hs : ∀ x ∈ s, x ∈ X) :
    ∃ i, s.prod ∈ 𝒜 i := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by rw [Multiset.prod_zero]; exact SetLike.GradedOne.one_mem⟩
  | cons a s ih =>
    obtain ⟨i, hi⟩ := hX a (hs a (Multiset.mem_cons_self a s))
    obtain ⟨j, hj⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    exact ⟨i + j, by rw [Multiset.prod_cons]; exact SetLike.mul_mem_graded hi hj⟩

def monomialSpanOfCardLt (X : Finset A) (ν : Aˣ) (n : ℕ) : AddSubgroup A :=
  AddSubgroup.closure {y | ∃ c₀ ∈ 𝒜 0, ∃ s : Multiset A, (∀ x ∈ s, x ∈ X) ∧ Multiset.card s < n ∧
    ∃ k : ℤ, y = c₀ * s.prod * ((ν ^ k : Aˣ) : A)}

def spanProdsOfCard (X : Finset A) (n : ℕ) : Ideal A :=
  Ideal.span {y | ∃ s : Multiset A, (∀ x ∈ s, x ∈ X) ∧ Multiset.card s = n ∧ y = s.prod}

def weightedMonomialsOfCardLt (X : Finset A) (ν : Aˣ) (n : ℕ) (l : ℤ) : Set A :=
  {y | y ∈ 𝒜 l ∧ ∃ s : Multiset A, (∀ x ∈ s, x ∈ X) ∧ Multiset.card s < n ∧ ∃ k : ℤ, y = s.prod * ((ν ^ k : Aˣ) : A)}

theorem forall_mem_cons_of_forall_mem {X : Finset A} {x : A} (hx : x ∈ X) {s : Multiset A} (hs : ∀ z ∈ s, z ∈ X) :
    ∀ z ∈ x ::ₘ s, z ∈ X := by
  intro z hz
  rcases Multiset.mem_cons.1 hz with rfl | hz
  exacts [hx, hs z hz]

theorem mul_mem_monomialSpanOfCardLt_succ {X : Finset A} {ν : Aˣ} {n : ℕ} {x : A} (hx : x ∈ X) {w : A} (hw : w ∈ monomialSpanOfCardLt 𝒜 X ν n) :
    x * w ∈ monomialSpanOfCardLt 𝒜 X ν (n + 1) := by
  induction hw using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c₀, hc₀, s, hs, hcard, k, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c₀, hc₀, x ::ₘ s, forall_mem_cons_of_forall_mem hx hs, ?_, k, ?_⟩
    · rw [Multiset.card_cons]; omega
    · rw [Multiset.prod_cons]; ring
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

theorem mul_mem_spanProdsOfCard_succ {X : Finset A} {n : ℕ} {x : A} (hx : x ∈ X) {e : A} (he : e ∈ spanProdsOfCard X n) : x * e ∈ spanProdsOfCard X (n + 1) := by
  have he' : e ∈ Submodule.span A {y | ∃ s : Multiset A, (∀ x ∈ s, x ∈ X) ∧ Multiset.card s = n ∧ y = s.prod} := he
  clear he
  induction he' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hcard, rfl⟩ := hy
    exact Ideal.subset_span ⟨x ::ₘ s, forall_mem_cons_of_forall_mem hx hs, by rw [Multiset.card_cons, hcard],
      by rw [Multiset.prod_cons]⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r ha

theorem exists_monomialSpanOfCardLt_sub_mem_spanProdsOfCard {X : Finset A} {ν : Aˣ}
    (hc : ∀ (i : ℤ) (c : A), c ∈ 𝒜 i → ∃ (k : ℤ) (c₀ : A), c₀ ∈ 𝒜 0 ∧
      c - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span (X : Set A)) :
    ∀ (n : ℕ) (y : A), ∃ w ∈ monomialSpanOfCardLt 𝒜 X ν n, y - w ∈ spanProdsOfCard X n := by
  intro n
  induction n with
  | zero =>
    intro y
    have h1 : (1 : A) ∈ spanProdsOfCard X 0 := Ideal.subset_span ⟨0, by simp, by simp, by simp⟩
    exact ⟨0, zero_mem _, by rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]; trivial⟩
  | succ n ih =>
    have hom : ∀ (i : ℤ) (c : A), c ∈ 𝒜 i → ∃ w ∈ monomialSpanOfCardLt 𝒜 X ν (n + 1), c - w ∈ spanProdsOfCard X (n + 1) := by
      intro i c hci
      obtain ⟨k, c₀, hc₀, hmem⟩ := hc i c hci
      obtain ⟨m, f, g, hsum⟩ := Submodule.mem_span_set'.1 hmem
      choose w hw he using fun j => ih (f j)
      refine ⟨c₀ * ((ν ^ k : Aˣ) : A) + ∑ j, (g j : A) * w j,
        add_mem ?_ (sum_mem fun j _ => mul_mem_monomialSpanOfCardLt_succ 𝒜 (Finset.mem_coe.1 (g j).2) (hw j)), ?_⟩
      · exact AddSubgroup.subset_closure ⟨c₀, hc₀, 0, by simp, by simp, k, by simp⟩
      · have : c - (c₀ * ((ν ^ k : Aˣ) : A) + ∑ j, (g j : A) * w j) = ∑ j, (g j : A) * (f j - w j) := by
          rw [sub_add_eq_sub_sub, ← hsum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_eq_mul]; ring
        rw [this]
        exact sum_mem fun j _ => mul_mem_spanProdsOfCard_succ (Finset.mem_coe.1 (g j).2) (he j)
    intro y
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 y]
    refine Finset.sum_induction _ (fun y => ∃ w ∈ monomialSpanOfCardLt 𝒜 X ν (n + 1), y - w ∈ spanProdsOfCard X (n + 1)) ?_ ?_ ?_
    · rintro a b ⟨w1, hw1, he1⟩ ⟨w2, hw2, he2⟩
      exact ⟨w1 + w2, add_mem hw1 hw2, by rw [add_sub_add_comm]; exact add_mem he1 he2⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
    · intro i _; exact hom i _ (SetLike.coe_mem _)

theorem spanProdsOfCard_le_span_zero_inf {X : Finset A} {ν : Aˣ} {d : ℕ} (hX : ∀ x ∈ X, ∃ i, x ∈ 𝒜 i) (hd : 1 ≤ d)
    (hν : (ν : A) ∈ 𝒜 d) :
    spanProdsOfCard X (X.card * (d - 1) + 1) ≤ Ideal.span {y | y ∈ 𝒜 0 ∧ y ∈ Ideal.span (X : Set A)} := by
  classical
  rw [spanProdsOfCard, Ideal.span_le]
  rintro _ ⟨s, hs, hcard, rfl⟩
  have hsub : s.toFinset ⊆ X := fun x hx => hs x (Multiset.mem_toFinset.1 hx)
  have hsum : ∑ x ∈ X, s.count x = Multiset.card s := by
    rw [← Multiset.toFinset_sum_count_eq]
    exact (Finset.sum_subset hsub fun x _ hx =>
      Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)).symm
  have hlt : ∑ _x ∈ X, (d - 1) < ∑ x ∈ X, s.count x := by
    rw [hsum, hcard, Finset.sum_const, smul_eq_mul]; omega
  obtain ⟨x, hxX, hx⟩ := Finset.exists_lt_of_sum_lt hlt
  have hrep : Multiset.replicate d x ≤ s := Multiset.le_count_iff_replicate_le.1 (by omega)
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hrep
  obtain ⟨w, hw⟩ := hX x hxX
  have h0 : x ^ d * ((ν ^ (-w) : Aˣ) : A) ∈ 𝒜 0 := by
    have := SetLike.mul_mem_graded (SetLike.pow_mem_graded d hw) (units_zpow_mem 𝒜 hν (-w))
    convert this using 2; rw [nsmul_eq_mul]; ring
  have hsp : x ^ d * ((ν ^ (-w) : Aˣ) : A) ∈ Ideal.span (X : Set A) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span hxX) d (by omega))
  have hu : ((ν ^ (-w) : Aˣ) : A) * ((ν ^ w : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have heq : (Multiset.replicate d x + t).prod =
      (x ^ d * ((ν ^ (-w) : Aˣ) : A)) * (((ν ^ w : Aˣ) : A) * t.prod) := by
    rw [Multiset.prod_add, Multiset.prod_replicate, mul_assoc, ← mul_assoc ((ν ^ (-w) : Aˣ) : A), hu, one_mul]
  rw [SetLike.mem_coe, heq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨h0, hsp⟩)

theorem decompose_mem_span_smul_span_of_subset_zero {S : Set A} (hS : S ⊆ 𝒜 0) {e : A} (he : e ∈ Ideal.span S) (l : ℤ) :
    (decompose 𝒜 e l : A) ∈ Ideal.span S • Ideal.span (𝒜 l : Set A) := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 he
  rw [← GradedRing.proj_apply, map_sum]
  refine sum_mem fun j _ => ?_
  have h := coe_decompose_mul_add_of_right_mem 𝒜 (i := l) (a := f j) (hS (g j).2)
  rw [add_zero] at h
  rw [GradedRing.proj_apply, smul_eq_mul (f j), h, mul_comm]
  exact Submodule.smul_mem_smul (Ideal.subset_span (g j).2) (Ideal.subset_span (SetLike.coe_mem _))

theorem decompose_mem_span_weightedMonomialsOfCardLt {X : Finset A} {ν : Aˣ} {d : ℕ} (hX : ∀ x ∈ X, ∃ i, x ∈ 𝒜 i) (hν : (ν : A) ∈ 𝒜 d)
    {n : ℕ} (l : ℤ) {w : A} (hw : w ∈ monomialSpanOfCardLt 𝒜 X ν n) :
    (decompose 𝒜 w l : A) ∈ Ideal.span (weightedMonomialsOfCardLt 𝒜 X ν n l) := by
  rw [← GradedRing.proj_apply]
  induction hw using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c₀, hc₀, s, hs, hcard, k, rfl⟩ := hy
    rw [GradedRing.proj_apply, mul_assoc]
    have h := coe_decompose_mul_add_of_left_mem 𝒜 (j := l) (b := s.prod * ((ν ^ k : Aˣ) : A)) hc₀
    rw [zero_add] at h
    rw [h]
    refine Ideal.mul_mem_left _ _ ?_
    obtain ⟨i, hi⟩ := exists_multiset_prod_mem 𝒜 hX s hs
    have hy : s.prod * ((ν ^ k : Aˣ) : A) ∈ 𝒜 (i + k * d) := SetLike.mul_mem_graded hi (units_zpow_mem 𝒜 hν k)
    by_cases hil : i + k * d = l
    · have hy' : s.prod * ((ν ^ k : Aˣ) : A) ∈ 𝒜 l := hil ▸ hy
      rw [decompose_of_mem_same 𝒜 hy']
      exact Ideal.subset_span ⟨hy', s, hs, hcard, k, rfl⟩
    · rw [decompose_of_mem_ne 𝒜 hy hil]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

theorem weightedMonomialsOfCardLt_finite {X : Finset A} {ν : Aˣ} {d : ℕ} (hν : (ν : A) ∈ 𝒜 d) (hd : 1 ≤ d) (n : ℕ) (l : ℤ) :
    (weightedMonomialsOfCardLt 𝒜 X ν n l).Finite := by
  classical
  let T : Finset (Multiset A) := (Multiset.powerset (n • X.val)).toFinset
  have hsub : weightedMonomialsOfCardLt 𝒜 X ν n l ⊆
      ⋃ s ∈ (T : Set (Multiset A)), {y | y ∈ 𝒜 l ∧ ∃ k : ℤ, y = s.prod * ((ν ^ k : Aˣ) : A)} := by
    rintro y ⟨hy, s, hs, hcard, k, rfl⟩
    refine Set.mem_biUnion (x := s) ?_ ⟨hy, k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul]
    by_cases ha : a ∈ X
    · rw [Multiset.count_eq_one_of_mem X.nodup ha]
      have := Multiset.count_le_card a s
      omega
    · rw [Multiset.count_eq_zero.2 (fun h => ha (hs a h))]; exact Nat.zero_le _
  refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun s _ => ?_) hsub
  apply Set.Subsingleton.finite
  rintro _ ⟨h1, k1, rfl⟩ _ ⟨h2, k2, rfl⟩
  by_cases hk : k1 = k2
  · rw [hk]
  · have e2 : s.prod * ((ν ^ k2 : Aˣ) : A) = (s.prod * ((ν ^ k1 : Aˣ) : A)) * ((ν ^ (k2 - k1) : Aˣ) : A) := by
      rw [mul_assoc, ← Units.val_mul, ← zpow_add, show k1 + (k2 - k1) = k2 by ring]
    have hm : s.prod * ((ν ^ k2 : Aˣ) : A) ∈ 𝒜 (l + (k2 - k1) * d) :=
      e2 ▸ SetLike.mul_mem_graded h1 (units_zpow_mem 𝒜 hν _)
    have hne : l + (k2 - k1) * (d : ℤ) ≠ l := by
      intro h
      have h' : (k2 - k1) * (d : ℤ) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact hk (by linarith)
      · omega
    have z2 : s.prod * ((ν ^ k2 : Aˣ) : A) = 0 := eq_zero_of_mem_of_mem_of_ne 𝒜 hm h2 hne
    have z : s.prod = 0 := by
      calc s.prod = s.prod * ((ν ^ k2 : Aˣ) : A) * ((ν ^ (-k2) : Aˣ) : A) := by
            rw [mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
        _ = 0 := by rw [z2, zero_mul]
    rw [z, zero_mul, zero_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedMonomialNakayama
