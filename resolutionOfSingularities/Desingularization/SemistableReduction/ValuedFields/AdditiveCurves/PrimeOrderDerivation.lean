import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

structure PrimeOrderData (A : Type*) [CommRing A] (p : ℕ) where
  T : A →+* A
  π : A
  D : A → A
  hT : ∀ x, T x = x + π * D x
  hπ : ∀ x, π * x = 0 → x = 0
  Dπ : D π = 0
  hp : ∀ x, T^[p] x = x

namespace PrimeOrderData
variable {A : Type*} [CommRing A] {p : ℕ} (S : PrimeOrderData A p)

lemma eq_of_mul_eq {x y : A} (h : S.π * x = S.π * y) : x = y := by
  have := S.hπ (x - y) (by rw [mul_sub, h, sub_self]); exact sub_eq_zero.mp this

lemma uniformizer_mul_map (x : A) : S.π * S.D x = S.T x - x := by rw [S.hT]; ring

lemma map_add (x y : A) : S.D (x + y) = S.D x + S.D y :=
  S.eq_of_mul_eq (by rw [mul_add, S.uniformizer_mul_map, S.uniformizer_mul_map, S.uniformizer_mul_map, _root_.map_add]; ring)

lemma map_zero : S.D 0 = 0 := S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, _root_.map_zero]; ring)

lemma map_neg (x : A) : S.D (-x) = -S.D x :=
  S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, _root_.map_neg, mul_neg, S.uniformizer_mul_map]; ring)

lemma map_sub (x y : A) : S.D (x - y) = S.D x - S.D y := by
  rw [sub_eq_add_neg, S.map_add, S.map_neg, ← sub_eq_add_neg]

lemma map_mul (x y : A) : S.D (x * y) = x * S.D y + S.D x * S.T y :=
  S.eq_of_mul_eq (by
    have h1 := S.uniformizer_mul_map y; have h2 := S.uniformizer_mul_map x
    rw [S.uniformizer_mul_map, _root_.map_mul, mul_add, ← mul_assoc, mul_comm S.π x, mul_assoc, h1, ← mul_assoc, h2]; ring)

lemma shift_of_map {y : A} (hy : S.D y = 0) : S.T y = y := by rw [S.hT, hy, mul_zero, add_zero]

lemma map_mul_const {y : A} (hy : S.D y = 0) (x : A) : S.D (y * x) = y * S.D x := by
  rw [S.map_mul, hy, zero_mul, add_zero]

lemma map_one : S.D 1 = 0 := S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, _root_.map_one]; ring)

lemma shift_uniformizer : S.T S.π = S.π := S.shift_of_map S.Dπ

lemma map_uniformizer_pow (n : ℕ) : S.D (S.π ^ n) = 0 := S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, map_pow, S.shift_uniformizer]; ring)

lemma iterate_shift_sub (n : ℕ) (x : A) :
    (fun y => S.T y - y)^[n] x = S.π ^ n * S.D^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ← S.uniformizer_mul_map,
      S.map_mul_const (S.map_uniformizer_pow n)]; ring

end PrimeOrderData

namespace PrimeOrderData
variable {A : Type*} [CommRing A] {p : ℕ} (S : PrimeOrderData A p)

lemma eq_of_pow_mul_eq (n : ℕ) {x : A} (h : S.π ^ n * x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih => exact S.hπ x (ih (by rw [← mul_assoc, ← pow_succ]; exact h))

instance instCharPEnd (p : ℕ) [CharP A p] : CharP (AddMonoid.End A) p := by
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg (fun f : AddMonoid.End A => f 1) h
    simp only [AddMonoid.End.natCast_apply, nsmul_eq_mul, mul_one] at this
    exact (CharP.cast_eq_zero_iff A p n).mp (by simpa using this)
  · ext x
    simp only [AddMonoid.End.natCast_apply, nsmul_eq_mul]
    rw [(CharP.cast_eq_zero_iff A p n).mpr h]; simp

lemma sub_iterate_char [hp : Fact p.Prime] [CharP A p] (x : A) :
    (fun y => S.T y - y)^[p] x = S.T^[p] x - x := by
  let E : AddMonoid.End A := S.T.toAddMonoidHom
  have hc : (E - 1) ^ p = E ^ p - 1 := by
    have := sub_pow_char_of_commute (p := p) (Commute.one_right E); rwa [one_pow] at this
  have h1 := congrArg (fun f : AddMonoid.End A => f x) hc
  simp only [AddMonoid.End.coe_pow] at h1
  have hE : ⇑(E - 1) = fun y => S.T y - y := by
    funext y; rfl
  rw [hE] at h1
  rw [h1]; show (E ^ p) x - (1 : AddMonoid.End A) x = _
  rw [AddMonoid.End.coe_pow]; rfl

lemma map_pow_char [Fact p.Prime] [CharP A p] (x : A) : S.D^[p] x = 0 :=
  S.eq_of_pow_mul_eq p (by rw [← S.iterate_shift_sub, S.sub_iterate_char, S.hp, sub_self])

end PrimeOrderData

namespace PrimeOrderData
variable {A : Type*} [CommRing A] {p : ℕ} (S : PrimeOrderData A p)

def derivationHom : AddMonoid.End A where
  toFun := S.D
  map_zero' := S.map_zero
  map_add' := S.map_add

lemma iterate_eq (k : ℕ) : ⇑(S.derivationHom ^ k) = S.D^[k] := by
  rw [AddMonoid.End.coe_pow]; rfl

lemma iterate_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → A) :
    S.D^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, S.D^[k] (f i) := by
  rw [← S.iterate_eq, map_sum]

lemma iterate_sub (k : ℕ) (a b : A) : S.D^[k] (a - b) = S.D^[k] a - S.D^[k] b := by
  rw [← S.iterate_eq, _root_.map_sub]

lemma iterate_zero (k : ℕ) : S.D^[k] (0 : A) = 0 := by rw [← S.iterate_eq, _root_.map_zero]

lemma map_of_mul_natCast {y : A} {n : ℕ} (h : y * n = 1) : S.D y = 0 := by
  have h1 : S.T y * n = 1 := by rw [← _root_.map_natCast S.T, ← _root_.map_mul, h, _root_.map_one]
  have h2 : S.T y = y := by
    calc S.T y = S.T y * (n * y) := by rw [mul_comm (n : A) y, h, mul_one]
      _ = y := by rw [← mul_assoc, h1, one_mul]
  exact S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, h2, sub_self, mul_zero])

def constantCoeff (h : A) (m : ℕ) : A := ∏ i ∈ Finset.range m, (h - i * S.π)

lemma map_snd_succ {h : A} (hh : S.D h = 1) (m : ℕ) :
    S.D (S.constantCoeff h (m + 1)) = (m + 1 : ℕ) * S.constantCoeff h m := by
  apply S.eq_of_mul_eq
  rw [S.uniformizer_mul_map]
  have hTh : S.T h = h + S.π := by rw [S.hT, hh, mul_one]
  have e1 : S.T (S.constantCoeff h (m + 1)) = (h + S.π) * S.constantCoeff h m := by
    simp only [constantCoeff, map_prod, _root_.map_sub, _root_.map_mul, _root_.map_natCast, hTh, S.shift_uniformizer]
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · apply Finset.prod_congr rfl; intro i _; push_cast; ring
  have e2 : S.constantCoeff h (m + 1) = S.constantCoeff h m * (h - m * S.π) := by
    simp only [constantCoeff]; rw [Finset.prod_range_succ]
  rw [e1, e2]; push_cast; ring

variable [hp : Fact p.Prime] [CharP A p]

lemma isUnit_factor {m : ℕ} (hm : m < p) : IsUnit ((m.factorial : ℕ) : A) := by
  have hc : (m.factorial).Coprime p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      (fun h => by have := (Nat.Prime.dvd_factorial hp.out).1 h; omega))
  have hu : IsUnit ((m.factorial : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have := hu.map (ZMod.castHom (dvd_refl p) A)
  rwa [_root_.map_natCast] at this

noncomputable def leadingCoeff (h : A) (m : ℕ) : A := S.constantCoeff h m * Ring.inverse ((m.factorial : ℕ) : A)

lemma fst_zero (h : A) : S.leadingCoeff h 0 = 1 := by simp [leadingCoeff, constantCoeff]

lemma map_fst_succ {h : A} (hh : S.D h = 1) {m : ℕ} (hm : m + 1 < p) :
    S.D (S.leadingCoeff h (m + 1)) = S.leadingCoeff h m := by
  have u1 := isUnit_factor (A := A) (p := p) hm
  have u0 := isUnit_factor (A := A) (p := p) (show m < p by omega)
  have hi1 : Ring.inverse (((m + 1).factorial : ℕ) : A) * ((m + 1).factorial : ℕ) = 1 :=
    Ring.inverse_mul_cancel _ u1
  have hi0 : Ring.inverse ((m.factorial : ℕ) : A) * (m.factorial : ℕ) = 1 :=
    Ring.inverse_mul_cancel _ u0
  have key : ((m + 1 : ℕ) : A) * Ring.inverse (((m + 1).factorial : ℕ) : A) =
      Ring.inverse ((m.factorial : ℕ) : A) := by
    calc ((m + 1 : ℕ) : A) * Ring.inverse (((m + 1).factorial : ℕ) : A)
        = ((m + 1 : ℕ) : A) * Ring.inverse (((m + 1).factorial : ℕ) : A) *
            ((m.factorial : ℕ) * Ring.inverse ((m.factorial : ℕ) : A)) := by
          rw [mul_comm ((m.factorial : ℕ) : A), hi0, mul_one]
      _ = Ring.inverse (((m + 1).factorial : ℕ) : A) * (((m + 1).factorial : ℕ) : A) *
            Ring.inverse ((m.factorial : ℕ) : A) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ = _ := by rw [hi1, one_mul]
  rw [leadingCoeff, S.map_mul, S.map_of_mul_natCast hi1, mul_zero, zero_add, S.shift_of_map (S.map_of_mul_natCast hi1),
    S.map_snd_succ hh, leadingCoeff]
  calc ((m + 1 : ℕ) : A) * S.constantCoeff h m * Ring.inverse (((m + 1).factorial : ℕ) : A)
      = S.constantCoeff h m * (((m + 1 : ℕ) : A) * Ring.inverse (((m + 1).factorial : ℕ) : A)) := by ring
    _ = _ := by rw [key]

end PrimeOrderData

namespace PrimeOrderData
variable {A : Type*} [CommRing A] {p : ℕ} (S : PrimeOrderData A p) [hp : Fact p.Prime] [CharP A p]

lemma iterate_mul_fst {h : A} (hh : S.D h = 1) {y : A} (hy : S.D y = 0) (k : ℕ) {m : ℕ} (hm : m < p) :
    S.D^[k] (y * S.leadingCoeff h m) = if k ≤ m then y * S.leadingCoeff h (m - k) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : k + 1 ≤ m
    · rw [if_pos (by omega), if_pos h1, S.map_mul_const hy]
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, S.map_fst_succ hh (by omega)]
    · rw [if_neg h1]
      by_cases h2 : k ≤ m
      · rw [if_pos h2, S.map_mul_const hy, show m - k = 0 by omega, S.fst_zero, S.map_one, mul_zero]
      · rw [if_neg h2, S.map_zero]

lemma decomposition_induction {h : A} (hh : S.D h = 1) (n : ℕ) (hn : n ≤ p) (x : A) (hx : S.D^[n] x = 0) :
    ∃ z : ℕ → A, (∀ i, S.D (z i) = 0) ∧ x = ∑ i ∈ Finset.range n, z i * S.leadingCoeff h i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 0, fun _ => S.map_zero, by simpa using hx⟩
  | succ n ih =>
    set y := S.D^[n] x with hydef
    have hy : S.D y = 0 := by rw [hydef, ← Function.iterate_succ_apply' S.D]; exact hx
    have hx' : S.D^[n] (x - y * S.leadingCoeff h n) = 0 := by
      rw [S.iterate_sub, S.iterate_mul_fst hh hy n (by omega), if_pos le_rfl, Nat.sub_self, S.fst_zero,
        mul_one, ← hydef, sub_self]
    obtain ⟨z, hz, hsum⟩ := ih (by omega) _ hx'
    refine ⟨fun i => if i = n then y else z i, fun i => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [hy, hz i]
    · rw [Finset.sum_range_succ]; simp only [if_true]
      have : ∑ i ∈ Finset.range n, (if i = n then y else z i) * S.leadingCoeff h i =
          ∑ i ∈ Finset.range n, z i * S.leadingCoeff h i :=
        Finset.sum_congr rfl (fun i hi => by rw [if_neg (by simp at hi; omega)])
      rw [this, ← hsum]; ring

lemma exists_decomposition {h : A} (hh : S.D h = 1) (x : A) :
    ∃ z : ℕ → A, (∀ i, S.D (z i) = 0) ∧ x = ∑ i ∈ Finset.range p, z i * S.leadingCoeff h i :=
  S.decomposition_induction hh p le_rfl x (S.map_pow_char x)

lemma eq_of_decomposition {h : A} (hh : S.D h = 1) (n : ℕ) (hn : n ≤ p) (z : ℕ → A)
    (hz : ∀ i, S.D (z i) = 0) (hs : ∑ i ∈ Finset.range n, z i * S.leadingCoeff h i = 0) :
    ∀ i < n, z i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hzn : z n = 0 := by
      have := congrArg (S.D^[n]) hs
      rw [S.iterate_sum, S.iterate_zero, Finset.sum_range_succ] at this
      have h0 : ∑ i ∈ Finset.range n, S.D^[n] (z i * S.leadingCoeff h i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          simp at hi; rw [S.iterate_mul_fst hh (hz i) n (by omega), if_neg (by omega)])
      rw [h0, zero_add, S.iterate_mul_fst hh (hz n) n (by omega), if_pos le_rfl, Nat.sub_self,
        S.fst_zero, mul_one] at this
      exact this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (by omega) (by rw [Finset.sum_range_succ, hzn, zero_mul, add_zero] at hs; exact hs) i hi
    · exact hzn

lemma unique {h : A} (hh : S.D h = 1) (z : ℕ → A) (hz : ∀ i, S.D (z i) = 0)
    (hs : ∑ i ∈ Finset.range p, z i * S.leadingCoeff h i = 0) : ∀ i < p, z i = 0 :=
  S.eq_of_decomposition hh p le_rfl z hz hs

end PrimeOrderData

namespace PrimeOrderData
variable {A : Type*} [CommRing A] {p : ℕ} (S : PrimeOrderData A p) [hp : Fact p.Prime] [CharP A p]

lemma map_of_isUnit {y a : A} (h : y * a = 1) (ha : S.D a = 0) : S.D y = 0 := by
  have h1 : S.T y * a = 1 := by rw [← S.shift_of_map ha, ← _root_.map_mul, h, _root_.map_one]
  have h2 : S.T y = y := by
    calc S.T y = S.T y * (a * y) := by rw [mul_comm a y, h, mul_one]
      _ = y := by rw [← mul_assoc, h1, one_mul]
  exact S.eq_of_mul_eq (by rw [S.uniformizer_mul_map, h2, sub_self, mul_zero])

lemma inv_mem {R : Set A} (hR : ∀ r ∈ R, S.D r = 0) {h : A} (hh : S.D h = 1)
    (hex : ∀ x, ∃ r : ℕ → A, (∀ i, r i ∈ R) ∧ x = ∑ i ∈ Finset.range p, r i * S.leadingCoeff h i)
    (x : A) (hx : S.D x = 0) : x ∈ R := by
  obtain ⟨r, hr, hxr⟩ := hex x
  have := S.unique hh (fun i => r i - if i = 0 then x else 0) (fun i => by
      split_ifs
      · rw [S.map_sub, hR _ (hr i), hx, sub_zero]
      · rw [S.map_sub, hR _ (hr i), S.map_zero, sub_zero]) (by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hxr, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_range, hp.out.pos, if_true, S.fst_zero, mul_one, sub_self])
    0 hp.out.pos
  simp only [if_true, sub_eq_zero] at this
  rw [← this]; exact hr 0

end PrimeOrderData
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient
