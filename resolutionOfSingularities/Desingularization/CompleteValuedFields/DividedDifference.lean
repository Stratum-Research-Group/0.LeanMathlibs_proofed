import Mathlib

namespace Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

structure DividedDifferenceData (A : Type*) [CommRing A] (p : ℕ) where
  T : A →+* A
  π : A
  D : A → A
  hT : ∀ x, T x = x + π * D x
  hπ : ∀ x, π * x = 0 → x = 0
  Dπ : D π = 0
  hp : ∀ x, T^[p] x = x

namespace DividedDifferenceData
variable {A : Type*} [CommRing A] {p : ℕ} (S : DividedDifferenceData A p)

lemma eq_of_π_mul_eq {x y : A} (h : S.π * x = S.π * y) : x = y := by
  have := S.hπ (x - y) (by rw [mul_sub, h, sub_self]); exact sub_eq_zero.mp this

lemma pi_mul_divDiff (x : A) : S.π * S.D x = S.T x - x := by rw [S.hT]; ring

lemma divDiff_add (x y : A) : S.D (x + y) = S.D x + S.D y :=
  S.eq_of_π_mul_eq (by rw [mul_add, S.pi_mul_divDiff, S.pi_mul_divDiff, S.pi_mul_divDiff, map_add]; ring)

lemma divDiff_zero : S.D 0 = 0 := S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, map_zero]; ring)

lemma divDiff_neg (x : A) : S.D (-x) = -S.D x :=
  S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, map_neg, mul_neg, S.pi_mul_divDiff]; ring)

lemma divDiff_sub (x y : A) : S.D (x - y) = S.D x - S.D y := by
  rw [sub_eq_add_neg, S.divDiff_add, S.divDiff_neg, ← sub_eq_add_neg]

lemma divDiff_mul (x y : A) : S.D (x * y) = x * S.D y + S.D x * S.T y :=
  S.eq_of_π_mul_eq (by
    have h1 := S.pi_mul_divDiff y; have h2 := S.pi_mul_divDiff x
    rw [S.pi_mul_divDiff, map_mul, mul_add, ← mul_assoc, mul_comm S.π x, mul_assoc, h1, ← mul_assoc, h2]; ring)

lemma endo_eq_self_of_divDiff_eq_zero {y : A} (hy : S.D y = 0) : S.T y = y := by rw [S.hT, hy, mul_zero, add_zero]

lemma divDiff_mul_of_divDiff_eq_zero {y : A} (hy : S.D y = 0) (x : A) : S.D (y * x) = y * S.D x := by
  rw [S.divDiff_mul, hy, zero_mul, add_zero]

lemma divDiff_one : S.D 1 = 0 := S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, map_one]; ring)

lemma endo_π : S.T S.π = S.π := S.endo_eq_self_of_divDiff_eq_zero S.Dπ

lemma divDiff_π_pow (n : ℕ) : S.D (S.π ^ n) = 0 := S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, map_pow, S.endo_π]; ring)

lemma iterate_endo_sub_self_eq_pi_pow_mul (n : ℕ) (x : A) :
    (fun y => S.T y - y)^[n] x = S.π ^ n * S.D^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ← S.pi_mul_divDiff,
      S.divDiff_mul_of_divDiff_eq_zero (S.divDiff_π_pow n)]; ring

end DividedDifferenceData

namespace DividedDifferenceData
variable {A : Type*} [CommRing A] {p : ℕ} (S : DividedDifferenceData A p)

lemma eq_zero_of_pi_pow_mul_eq_zero (n : ℕ) {x : A} (h : S.π ^ n * x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih => exact S.hπ x (ih (by rw [← mul_assoc, ← pow_succ]; exact h))

instance instCharPAddMonoidEnd (p : ℕ) [CharP A p] : CharP (AddMonoid.End A) p := by
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg (fun f : AddMonoid.End A => f 1) h
    simp only [AddMonoid.End.natCast_apply, nsmul_eq_mul, mul_one] at this
    exact (CharP.cast_eq_zero_iff A p n).mp (by simpa using this)
  · ext x
    simp only [AddMonoid.End.natCast_apply, nsmul_eq_mul]
    rw [(CharP.cast_eq_zero_iff A p n).mpr h]; simp

lemma iterate_endo_sub_self_char [hp : Fact p.Prime] [CharP A p] (x : A) :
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

lemma iterate_divDiff_prime_eq_zero [Fact p.Prime] [CharP A p] (x : A) : S.D^[p] x = 0 :=
  S.eq_zero_of_pi_pow_mul_eq_zero p (by rw [← S.iterate_endo_sub_self_eq_pi_pow_mul, S.iterate_endo_sub_self_char, S.hp, sub_self])

end DividedDifferenceData

namespace DividedDifferenceData
variable {A : Type*} [CommRing A] {p : ℕ} (S : DividedDifferenceData A p)

def divDiffAddHom : AddMonoid.End A where
  toFun := S.D
  map_zero' := S.divDiff_zero
  map_add' := S.divDiff_add

lemma coe_divDiffAddHom_pow (k : ℕ) : ⇑(S.divDiffAddHom ^ k) = S.D^[k] := by
  rw [AddMonoid.End.coe_pow]; rfl

lemma iterate_divDiff_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → A) :
    S.D^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, S.D^[k] (f i) := by
  rw [← S.coe_divDiffAddHom_pow, map_sum]

lemma iterate_divDiff_sub (k : ℕ) (a b : A) : S.D^[k] (a - b) = S.D^[k] a - S.D^[k] b := by
  rw [← S.coe_divDiffAddHom_pow, map_sub]

lemma iterate_divDiff_zero (k : ℕ) : S.D^[k] (0 : A) = 0 := by rw [← S.coe_divDiffAddHom_pow, map_zero]

lemma divDiff_eq_zero_of_mul_natCast_eq_one {y : A} {n : ℕ} (h : y * n = 1) : S.D y = 0 := by
  have h1 : S.T y * n = 1 := by rw [← map_natCast S.T, ← map_mul, h, map_one]
  have h2 : S.T y = y := by
    calc S.T y = S.T y * (n * y) := by rw [mul_comm (n : A) y, h, mul_one]
      _ = y := by rw [← mul_assoc, h1, one_mul]
  exact S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, h2, sub_self, mul_zero])

def fallingProduct (h : A) (m : ℕ) : A := ∏ i ∈ Finset.range m, (h - i * S.π)

lemma divDiff_fallingProduct_succ {h : A} (hh : S.D h = 1) (m : ℕ) :
    S.D (S.fallingProduct h (m + 1)) = (m + 1 : ℕ) * S.fallingProduct h m := by
  apply S.eq_of_π_mul_eq
  rw [S.pi_mul_divDiff]
  have hTh : S.T h = h + S.π := by rw [S.hT, hh, mul_one]
  have e1 : S.T (S.fallingProduct h (m + 1)) = (h + S.π) * S.fallingProduct h m := by
    simp only [fallingProduct, map_prod, map_sub, map_mul, map_natCast, hTh, S.endo_π]
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · apply Finset.prod_congr rfl; intro i _; push_cast; ring
  have e2 : S.fallingProduct h (m + 1) = S.fallingProduct h m * (h - m * S.π) := by
    simp only [fallingProduct]; rw [Finset.prod_range_succ]
  rw [e1, e2]; push_cast; ring

variable [hp : Fact p.Prime] [CharP A p]

lemma isUnit_factorial_of_lt {m : ℕ} (hm : m < p) : IsUnit ((m.factorial : ℕ) : A) := by
  have hc : (m.factorial).Coprime p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      (fun h => by have := (Nat.Prime.dvd_factorial hp.out).1 h; omega))
  have hu : IsUnit ((m.factorial : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have := hu.map (ZMod.castHom (dvd_refl p) A)
  rwa [map_natCast] at this

noncomputable def fallingBinomial (h : A) (m : ℕ) : A := S.fallingProduct h m * Ring.inverse ((m.factorial : ℕ) : A)

lemma fallingBinomial_zero (h : A) : S.fallingBinomial h 0 = 1 := by simp [fallingBinomial, fallingProduct]

lemma divDiff_fallingBinomial_succ {h : A} (hh : S.D h = 1) {m : ℕ} (hm : m + 1 < p) :
    S.D (S.fallingBinomial h (m + 1)) = S.fallingBinomial h m := by
  have u1 := isUnit_factorial_of_lt (A := A) (p := p) hm
  have u0 := isUnit_factorial_of_lt (A := A) (p := p) (show m < p by omega)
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
  rw [fallingBinomial, S.divDiff_mul, S.divDiff_eq_zero_of_mul_natCast_eq_one hi1, mul_zero, zero_add, S.endo_eq_self_of_divDiff_eq_zero (S.divDiff_eq_zero_of_mul_natCast_eq_one hi1),
    S.divDiff_fallingProduct_succ hh, fallingBinomial]
  calc ((m + 1 : ℕ) : A) * S.fallingProduct h m * Ring.inverse (((m + 1).factorial : ℕ) : A)
      = S.fallingProduct h m * (((m + 1 : ℕ) : A) * Ring.inverse (((m + 1).factorial : ℕ) : A)) := by ring
    _ = _ := by rw [key]

end DividedDifferenceData

namespace DividedDifferenceData
variable {A : Type*} [CommRing A] {p : ℕ} (S : DividedDifferenceData A p) [hp : Fact p.Prime] [CharP A p]

lemma iterate_divDiff_mul_fallingBinomial {h : A} (hh : S.D h = 1) {y : A} (hy : S.D y = 0) (k : ℕ) {m : ℕ} (hm : m < p) :
    S.D^[k] (y * S.fallingBinomial h m) = if k ≤ m then y * S.fallingBinomial h (m - k) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : k + 1 ≤ m
    · rw [if_pos (by omega), if_pos h1, S.divDiff_mul_of_divDiff_eq_zero hy]
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, S.divDiff_fallingBinomial_succ hh (by omega)]
    · rw [if_neg h1]
      by_cases h2 : k ≤ m
      · rw [if_pos h2, S.divDiff_mul_of_divDiff_eq_zero hy, show m - k = 0 by omega, S.fallingBinomial_zero, S.divDiff_one, mul_zero]
      · rw [if_neg h2, S.divDiff_zero]

lemma exists_sum_fallingBinomial_of_iterate_eq_zero {h : A} (hh : S.D h = 1) (n : ℕ) (hn : n ≤ p) (x : A) (hx : S.D^[n] x = 0) :
    ∃ z : ℕ → A, (∀ i, S.D (z i) = 0) ∧ x = ∑ i ∈ Finset.range n, z i * S.fallingBinomial h i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 0, fun _ => S.divDiff_zero, by simpa using hx⟩
  | succ n ih =>
    set y := S.D^[n] x with hydef
    have hy : S.D y = 0 := by rw [hydef, ← Function.iterate_succ_apply' S.D]; exact hx
    have hx' : S.D^[n] (x - y * S.fallingBinomial h n) = 0 := by
      rw [S.iterate_divDiff_sub, S.iterate_divDiff_mul_fallingBinomial hh hy n (by omega), if_pos le_rfl, Nat.sub_self, S.fallingBinomial_zero,
        mul_one, ← hydef, sub_self]
    obtain ⟨z, hz, hsum⟩ := ih (by omega) _ hx'
    refine ⟨fun i => if i = n then y else z i, fun i => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [hy, hz i]
    · rw [Finset.sum_range_succ]; simp only [if_true]
      have : ∑ i ∈ Finset.range n, (if i = n then y else z i) * S.fallingBinomial h i =
          ∑ i ∈ Finset.range n, z i * S.fallingBinomial h i :=
        Finset.sum_congr rfl (fun i hi => by rw [if_neg (by simp at hi; omega)])
      rw [this, ← hsum]; ring

lemma exists_sum_fallingBinomial {h : A} (hh : S.D h = 1) (x : A) :
    ∃ z : ℕ → A, (∀ i, S.D (z i) = 0) ∧ x = ∑ i ∈ Finset.range p, z i * S.fallingBinomial h i :=
  S.exists_sum_fallingBinomial_of_iterate_eq_zero hh p le_rfl x (S.iterate_divDiff_prime_eq_zero x)

lemma coeffs_eq_zero_of_sum_mul_fallingBinomial_of_le {h : A} (hh : S.D h = 1) (n : ℕ) (hn : n ≤ p) (z : ℕ → A)
    (hz : ∀ i, S.D (z i) = 0) (hs : ∑ i ∈ Finset.range n, z i * S.fallingBinomial h i = 0) :
    ∀ i < n, z i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hzn : z n = 0 := by
      have := congrArg (S.D^[n]) hs
      rw [S.iterate_divDiff_sum, S.iterate_divDiff_zero, Finset.sum_range_succ] at this
      have h0 : ∑ i ∈ Finset.range n, S.D^[n] (z i * S.fallingBinomial h i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          simp at hi; rw [S.iterate_divDiff_mul_fallingBinomial hh (hz i) n (by omega), if_neg (by omega)])
      rw [h0, zero_add, S.iterate_divDiff_mul_fallingBinomial hh (hz n) n (by omega), if_pos le_rfl, Nat.sub_self,
        S.fallingBinomial_zero, mul_one] at this
      exact this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (by omega) (by rw [Finset.sum_range_succ, hzn, zero_mul, add_zero] at hs; exact hs) i hi
    · exact hzn

lemma coeffs_eq_zero_of_sum_mul_fallingBinomial_eq_zero {h : A} (hh : S.D h = 1) (z : ℕ → A) (hz : ∀ i, S.D (z i) = 0)
    (hs : ∑ i ∈ Finset.range p, z i * S.fallingBinomial h i = 0) : ∀ i < p, z i = 0 :=
  S.coeffs_eq_zero_of_sum_mul_fallingBinomial_of_le hh p le_rfl z hz hs

end DividedDifferenceData

namespace DividedDifferenceData
variable {A : Type*} [CommRing A] {p : ℕ} (S : DividedDifferenceData A p) [hp : Fact p.Prime] [CharP A p]

lemma divDiff_eq_zero_of_mul_eq_one {y a : A} (h : y * a = 1) (ha : S.D a = 0) : S.D y = 0 := by
  have h1 : S.T y * a = 1 := by rw [← S.endo_eq_self_of_divDiff_eq_zero ha, ← map_mul, h, map_one]
  have h2 : S.T y = y := by
    calc S.T y = S.T y * (a * y) := by rw [mul_comm a y, h, mul_one]
      _ = y := by rw [← mul_assoc, h1, one_mul]
  exact S.eq_of_π_mul_eq (by rw [S.pi_mul_divDiff, h2, sub_self, mul_zero])

lemma mem_of_divDiff_eq_zero {R : Set A} (hR : ∀ r ∈ R, S.D r = 0) {h : A} (hh : S.D h = 1)
    (hex : ∀ x, ∃ r : ℕ → A, (∀ i, r i ∈ R) ∧ x = ∑ i ∈ Finset.range p, r i * S.fallingBinomial h i)
    (x : A) (hx : S.D x = 0) : x ∈ R := by
  obtain ⟨r, hr, hxr⟩ := hex x
  have := S.coeffs_eq_zero_of_sum_mul_fallingBinomial_eq_zero hh (fun i => r i - if i = 0 then x else 0) (fun i => by
      split_ifs
      · rw [S.divDiff_sub, hR _ (hr i), hx, sub_zero]
      · rw [S.divDiff_sub, hR _ (hr i), S.divDiff_zero, sub_zero]) (by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hxr, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_range, hp.out.pos, if_true, S.fallingBinomial_zero, mul_one, sub_self])
    0 hp.out.pos
  simp only [if_true, sub_eq_zero] at this
  rw [← this]; exact hr 0

end DividedDifferenceData
end Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure
