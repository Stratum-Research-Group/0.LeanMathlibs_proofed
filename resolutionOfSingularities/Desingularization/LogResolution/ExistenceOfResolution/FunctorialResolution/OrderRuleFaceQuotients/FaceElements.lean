import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.FiniteGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.FaceElements
universe u

section

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.eq_of_face_quotient_eq {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (u : M →* Multiplicative ℕ)
    (hu : ∀ m, q m = 1 → u m = 1) {a b : M} (h : q a = q b) : u a = u b := by
  obtain ⟨c, d, hc, hd, he⟩ := (hq.2 a b).1 h
  have key := congrArg u he
  rw [map_mul, map_mul, hu c hc, hu d hd, mul_one, mul_one] at key
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_factor_through_face_quotient {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (u : M →* Multiplicative ℕ)
    (hu : ∀ m, q m = 1 → u m = 1) : ∃ u' : M' →* Multiplicative ℕ, u'.comp q = u := by
  let s := Function.surjInv hq.1
  have hs : ∀ x, q (s x) = x := Function.surjInv_eq hq.1
  refine ⟨{ toFun := fun x => u (s x)
            map_one' := by
              rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.eq_of_face_quotient_eq hq u hu (show q (s 1) = q 1 by rw [hs, map_one]), map_one]
            map_mul' := by
              intro x y
              rw [← map_mul]
              exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.eq_of_face_quotient_eq hq u hu (by rw [hs, map_mul, hs, hs]) }, ?_⟩
  ext m
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.eq_of_face_quotient_eq hq u hu (hs (q m))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_face_element (hM : Monoid.FG M) {q : M →* M'} (hsharp : ∀ a : M', IsUnit a → a = 1) :
    ∃ c : M, q c = 1 ∧ ∀ u : M →* Multiplicative ℕ, Multiplicative.toAdd (u c) = 0 →
      ∀ m, q m = 1 → u m = 1 := by
  classical
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.exists_finset_generators hM
  let ex : t → ℕ := fun a => if q (a : M) = 1 then 1 else 0
  refine ⟨∏ a : t, (a : M) ^ ex a, ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    simp only [ex, map_pow]
    split_ifs with h
    · rw [h, one_pow]
    · rw [pow_zero]
  · intro u hu m hm
    obtain ⟨x, rfl⟩ := ht m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_apply_prod_pow, Finset.sum_eq_zero_iff] at hu
    apply Multiplicative.toAdd.injective
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_apply_prod_pow, toAdd_one]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases Nat.eq_zero_or_pos (x a) with h0 | hpos
    · rw [h0, zero_mul]
    · have hqa : q (a : M) = 1 := by
        apply hsharp
        rw [map_prod] at hm
        have hd : q (a : M) ∣ ∏ b : t, q ((b : M) ^ x b) := by
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
          rw [map_pow]
          exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 hpos)
        rw [hm] at hd
        exact isUnit_of_dvd_one hd
      have hz := hu a (Finset.mem_univ a)
      simp only [ex, hqa, if_true, one_mul] at hz
      rw [hz, mul_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.FaceElements
