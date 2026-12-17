import Mathlib
import Foliation.Algebra.HenselianValuationRing

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem ultrametric_norm_add_le_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem ultrametric_norm_sub_le_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_one hx (by rwa [norm_neg])

theorem ultrametric_norm_add_eq_left {x y : Ω} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem ultrametric_norm_sub_eq_left {x y : Ω} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_eq_left (by rwa [norm_neg])

theorem ultrametric_norm_sub_eq_right {x y : Ω} (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ := by
  rw [norm_sub_rev]; exact ultrametric_norm_sub_eq_left h

theorem ultrametric_norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_multiset_prod_eq_one_of_forall (s : Multiset Ω) (h : ∀ r ∈ s, ‖r‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)), one_mul]

theorem norm_multiset_prod_le_one_of_forall (s : Multiset Ω) (h : ∀ r ∈ s, ‖r‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (h a (Multiset.mem_cons_self _ _)) (norm_nonneg _)
      (ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)))

theorem norm_coeff_prod_X_sub_C_le_one (s : Multiset Ω) (hs : ∀ r ∈ s, ‖r‖ ≤ 1) (i : ℕ) :
    ‖(s.map (fun r => X - C r)).prod.coeff i‖ ≤ 1 := by
  have hmem : (s.map (fun r => X - C r)).prod ∈ lifts (Algebra.normLeOneValuationSubring Ω).subtype := by
    apply Subsemiring.multiset_prod_mem
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
    refine (mem_lifts _).mpr ⟨X - C ⟨r, (Algebra.mem_normLeOneValuationSubring_iff r).mpr (hs r hr)⟩, ?_⟩
    simp
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).mp hmem i
  rw [← ha]; exact Algebra.norm_le_one_of_normLeOneValuationSubring a

theorem norm_root_le_one_of_monic_of_norm_coeff_le_one {p : Polynomial Ω} (hm : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {r : Ω}
    (hr : p.IsRoot r) : ‖r‖ ≤ 1 := by
  by_contra h
  push Not at h
  have he : eval r p = 0 := hr
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at he
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · rw [hn] at he; simp at he
  · have h1 : ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i‖ ≤ ‖r‖ ^ (p.natDegree - 1) := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ p.natDegree - 1 := by have := Finset.mem_range.mp hi; omega
      calc ‖p.coeff i‖ * ‖r‖ ^ i ≤ 1 * ‖r‖ ^ (p.natDegree - 1) :=
            mul_le_mul (hc i) (pow_le_pow_right₀ h.le hi') (by positivity) zero_le_one
        _ = _ := one_mul _
    have h2 : ∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i = - r ^ p.natDegree :=
      eq_neg_of_add_eq_zero_left he
    rw [h2, norm_neg, norm_pow] at h1
    have : ‖r‖ ^ (p.natDegree - 1) < ‖r‖ ^ p.natDegree := pow_lt_pow_right₀ h (by omega)
    linarith

theorem exists_small_root_of_monic_of_norm_coeff_le_one [IsAlgClosed Ω] {p : Polynomial Ω} (hm : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1)
    (h0 : ‖p.coeff 0‖ < 1) : ∃ r, p.IsRoot r ∧ ‖r‖ < 1 := by
  by_contra hno
  push Not at hno
  have e := (IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hm
  have hroots : ∀ r ∈ p.roots, ‖r‖ = 1 := fun r hr =>
    le_antisymm (norm_root_le_one_of_monic_of_norm_coeff_le_one hm hc (isRoot_of_mem_roots hr)) (hno r (isRoot_of_mem_roots hr))
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_multiset_prod_eq_one_of_forall _ hroots] at h0
  exact lt_irrefl _ h0

variable {k : Type u} [Field k] [Algebra k Ω]

theorem exists_natCast_succ_far_from_finset [CharZero k] (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (s : Finset Ω) : ∃ j : ℕ, ∀ w ∈ s, 1 ≤ ‖w - algebraMap k Ω ((j : k) + 1)‖ := by
  by_contra hno
  push Not at hno
  choose f hf using hno
  obtain ⟨x, -, y, -, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (s.card + 1)) (t := s) (f := f) (by simp)
    (fun j _ => (hf j).1)
  have h1 := (hf x).2
  have h2 := (hf y).2
  rw [he] at h1
  have hne : ((x : k) + 1) - ((y : k) + 1) ≠ 0 := by
    rw [add_sub_add_right_eq_sub, sub_ne_zero]; exact_mod_cast hxy
  have hn := hk _ hne
  rw [_root_.map_sub] at hn
  have : ‖algebraMap k Ω ((x : k) + 1) - algebraMap k Ω ((y : k) + 1)‖ < 1 := by
    have e : algebraMap k Ω ((x : k) + 1) - algebraMap k Ω ((y : k) + 1) =
        (f y - algebraMap k Ω ((y : k) + 1)) - (f y - algebraMap k Ω ((x : k) + 1)) := by ring
    rw [e]
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 ?_)
    rwa [norm_neg]
  linarith

theorem eval_mem_subalgebra_of_coeff_mem (S : Subalgebra k Ω) (p : Polynomial Ω) (hp : ∀ i, p.coeff i ∈ S) {y : Ω}
    (hy : y ∈ S) : p.eval y ∈ S := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hp i) (Subalgebra.pow_mem _ hy _)

section Mobius
variable {K : Type*} [Field K]

theorem mobius_substitution_factor {b c u r x w z : K} (hc : c ≠ 0) (hw : w = (r - b) / c) (hwu : w - u ≠ 0)
    (hz : z = w / (w - u)) (hβ : x - 1 ≠ 0) :
    (x - 1) * ((b * (x - 1) + c * u * x) / (x - 1) - r) = (b + c * u - r) * (x - z) := by
  have hr : r = b + c * w := by rw [hw]; field_simp; ring
  subst hz hr
  field_simp
  ring

theorem mobius_substitution_inverse {a b c u w z : K} (hc : c ≠ 0) (hu : u ≠ 0) (hw : w = (a - b) / c) (hwu : w - u ≠ 0)
    (hz : z = w / (w - u)) : a = b + c * (u * z / (z - 1)) := by
  have ha : a = b + c * w := by rw [hw]; field_simp; ring
  have hz1 : z - 1 = u / (w - u) := by rw [hz]; field_simp; ring
  rw [hz1, hz, ha]
  field_simp

theorem mobius_substitution_ne_zero {b c u r w : K} (hc : c ≠ 0) (hw : w = (r - b) / c) (hwu : w - u ≠ 0) :
    b + c * u - r ≠ 0 := by
  have hr : r = b + c * w := by rw [hw]; field_simp; ring
  rw [hr]
  intro h
  apply hwu
  have : c * (u - w) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hc
  · rw [← neg_eq_zero, neg_sub]; exact h1

end Mobius

end Foliation.Curves.Local.Derivations
