import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]

def invModNat (p n : ℕ) : ℕ := ((n : ZMod p)⁻¹).val

omit [CharP A p] in
lemma inv_natCast_mul_self_of_pos_of_lt (n : ℕ) (hn : 0 < n) (hnp : n < p) : ((n : ZMod p))⁻¹ * (n : ZMod p) = 1 := by
  have hz : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hn h) (by omega)
  exact inv_mul_cancel₀ hz

lemma natCast_invModNat_mul (n : ℕ) (hn : 0 < n) (hnp : n < p) : ((invModNat p n : ℕ) : A) * (n : A) = 1 := by
  have := congrArg (ZMod.castHom (dvd_refl p) A) (inv_natCast_mul_self_of_pos_of_lt (p := p) n hn hnp)
  rw [map_mul, map_one, map_natCast] at this
  simpa [invModNat, ZMod.natCast_val, ZMod.castHom_apply] using this

variable (S : Subring A) (d : A →+ A)
    (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    {y : A} (hy : y ∈ S) (hdy : d y = 1)
include hleib hy hdy

lemma map_pow_succ (n : ℕ) : d (y ^ (n + 1)) = ((n + 1 : ℕ) : A) * y ^ n := by
  induction n with
  | zero => simp [hdy]
  | succ n ih =>
    rw [pow_succ, hleib _ (pow_mem hy _) _ hy, ih, hdy]
    push_cast; ring

lemma map_mul_pow_succ_of_map_eq_zero {c : A} (hc : c ∈ S) (hdc : d c = 0) (n : ℕ) :
    d (c * y ^ (n + 1)) = ((n + 1 : ℕ) : A) * c * y ^ n := by
  rw [hleib _ hc _ (pow_mem hy _), hdc, zero_mul, zero_add, map_pow_succ S d hleib hy hdy]; ring

omit hleib hy hdy in
lemma map_natCast_mul_of_map_eq_zero (c : A) (hdc : d c = 0) (m : ℕ) : d ((m : A) * c) = 0 := by
  rw [← nsmul_eq_mul, map_nsmul, hdc, smul_zero]

lemma coeff_eq_zero_of_sum_mul_pow_eq_zero (n : ℕ) (hn : n ≤ p) (c : ℕ → A) (hc : ∀ a, c a ∈ S ∧ d (c a) = 0)
    (h : ∑ a ∈ Finset.range n, c a * y ^ a = 0) : ∀ a < n, c a = 0 := by
  induction n generalizing c with
  | zero => intro a ha; omega
  | succ n ih =>
    have hd : ∑ a ∈ Finset.range n, ((a + 1 : ℕ) : A) * c (a + 1) * y ^ a = 0 := by
      have := congrArg d h
      rw [map_zero, Finset.sum_range_succ', map_add, map_sum] at this
      have e0 : d (c 0 * y ^ 0) = 0 := by simp [(hc 0).2]
      rw [e0, add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun a _ =>
        (map_mul_pow_succ_of_map_eq_zero S d hleib hy hdy (hc (a + 1)).1 (hc (a + 1)).2 a).symm
    have ih' := ih (by omega) (fun a => ((a + 1 : ℕ) : A) * c (a + 1))
      (fun a => ⟨mul_mem (natCast_mem S _) (hc _).1, map_natCast_mul_of_map_eq_zero d _ (hc _).2 _⟩) hd
    have hsucc : ∀ a < n, c (a + 1) = 0 := fun a ha => by
      have h1 := ih' a ha
      calc c (a + 1) = ((invModNat p (a + 1) : ℕ) : A) * ((a + 1 : ℕ) : A) * c (a + 1) := by
            rw [natCast_invModNat_mul (a + 1) (by omega) (by omega), one_mul]
        _ = 0 := by rw [mul_assoc, h1, mul_zero]
    have h0 : c 0 = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero
        (fun a ha => by rw [hsucc a (Finset.mem_range.1 ha), zero_mul])] at h
      simpa using h
    intro a ha
    cases a with
    | zero => exact h0
    | succ a => exact hsucc a (by omega)

lemma exists_eq_sum_range_mul_pow_of_iterate_eq_zero (hd : ∀ x ∈ S, d x ∈ S) (k : ℕ) (hk : k ≤ p) (f : A) (hf : f ∈ S)
    (hfk : d^[k] f = 0) :
    ∃ c : ℕ → A, (∀ a, c a ∈ S ∧ d (c a) = 0) ∧ f = ∑ a ∈ Finset.range k, c a * y ^ a := by
  induction k generalizing f with
  | zero => exact ⟨fun _ => 0, fun _ => ⟨S.zero_mem, map_zero d⟩, by simpa using hfk⟩
  | succ k ih =>
    obtain ⟨e, he, hfe⟩ := ih (by omega) (d f) (hd f hf)
      (by rwa [← Function.iterate_succ_apply])
    set g := ∑ a ∈ Finset.range k, ((invModNat p (a + 1) : ℕ) : A) * e a * y ^ (a + 1) with hg
    have hgS : g ∈ S := sum_mem fun a _ =>
      mul_mem (mul_mem (natCast_mem S _) (he a).1) (pow_mem hy _)
    have hdg : d g = d f := by
      rw [hg, map_sum, hfe]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [map_mul_pow_succ_of_map_eq_zero S d hleib hy hdy (mul_mem (natCast_mem S _) (he a).1)
        (map_natCast_mul_of_map_eq_zero d _ (he a).2 _), ← mul_assoc, mul_comm ((a + 1 : ℕ) : A),
        natCast_invModNat_mul (a + 1) (by omega) (by omega), one_mul]
    refine ⟨fun a => if a = 0 then f - g else ((invModNat p a : ℕ) : A) * e (a - 1), fun a => ?_, ?_⟩
    · by_cases ha : a = 0
      · simp only [ha, if_true]
        exact ⟨sub_mem hf hgS, by rw [map_sub, hdg, sub_self]⟩
      · simp only [ha, if_false]
        exact ⟨mul_mem (natCast_mem S _) (he _).1, map_natCast_mul_of_map_eq_zero d _ (he _).2 _⟩
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel, pow_zero, mul_one]
      rw [← hg]; ring

end

theorem exists_eq_sum_mul_pow_of_iterate_eq_zero {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A) (d : A →+ A)
    (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (hp : ∀ x ∈ S, d^[p] x = 0) (y : A) (hy : y ∈ S) (hdy : d y = 1) (f : A) (hf : f ∈ S) :
    ∃ c : Fin p → A, (∀ a, c a ∈ S ∧ d (c a) = 0) ∧ f = ∑ a, c a * y ^ (a : ℕ) := by
  obtain ⟨c, hc, hf'⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero (p := p) S d hleib hy hdy hd p le_rfl f hf (hp f hf)
  refine ⟨fun a => c a, fun a => hc a, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun a => c a * y ^ a)]
  exact hf'

theorem eq_zero_of_sum_mul_pow_eq_zero {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A) (d : A →+ A)
    (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (y : A) (hy : y ∈ S) (hdy : d y = 1) (c : Fin p → A) (hc : ∀ a, c a ∈ S ∧ d (c a) = 0)
    (h : ∑ a, c a * y ^ (a : ℕ) = 0) : c = 0 := by
  let c' : ℕ → A := fun n => if hn : n < p then c ⟨n, hn⟩ else 0
  have hc' : ∀ a, c' a ∈ S ∧ d (c' a) = 0 := fun a => by
    by_cases ha : a < p
    · simp only [c', ha, dif_pos]; exact hc _
    · simp only [c', ha, dif_neg, not_false_eq_true]; exact ⟨S.zero_mem, map_zero d⟩
  have hsum : ∑ a ∈ Finset.range p, c' a * y ^ a = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => c' a * y ^ a), ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [c', a.isLt]
  have := coeff_eq_zero_of_sum_mul_pow_eq_zero (p := p) S d hleib hy hdy p le_rfl c' hc' hsum
  funext a
  have h1 := this a a.isLt
  simpa [c', a.isLt] using h1

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
