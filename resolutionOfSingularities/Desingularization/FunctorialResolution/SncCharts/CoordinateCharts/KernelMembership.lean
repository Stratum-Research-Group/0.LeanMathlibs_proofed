import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelMembership
section

open Polynomial

variable {A L : Type*} [CommRing A] [CommRing L]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_eval₂_eq_mul_of_mem_map (ev : A →+* L) (J : Ideal A) (t c : A) (x : L) (hx : ev t * x = ev c)
    (H2 : ∀ g ∈ J, ∃ h, ev g = ev t * ev h) :
    ∀ p ∈ Ideal.map (C : A →+* A[X]) (J ⊔ Ideal.span {c}),
      ∃ h : A[X], p.eval₂ ev x = ev t * h.eval₂ ev x := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, ha, rfl⟩ := hq
    obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨h0, hh0⟩ := H2 g hg
    refine ⟨C h0 + C r * X, ?_⟩
    simp only [map_add, map_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hh0]
    rw [← hx]
    ring
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    exact ⟨h1 + h2, by rw [eval₂_add, eval₂_add, e1, e2, mul_add]⟩
  | smul a p _ hp =>
    obtain ⟨h1, e1⟩ := hp
    exact ⟨a * h1, by rw [smul_eq_mul, eval₂_mul, eval₂_mul, e1]; ring⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mem_map_of_eval₂_eq_zero (ev : A →+* L) (J : Ideal A) [hJ : J.IsPrime] (t c : A) (x : L) (hx : ev t * x = ev c)
    (ht : t ∈ J) (hc : c ∉ J) (H : ∀ g, ev g = 0 → g ∈ J) (H2 : ∀ g ∈ J, ∃ h, ev g = ev t * ev h) :
    ∀ d, ∀ p : A[X], p.natDegree = d → p.eval₂ ev x = 0 →
      p ∈ Ideal.map (C : A →+* A[X]) (J ⊔ Ideal.span {c}) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hd hp
  have hJ' : J ≤ J ⊔ Ideal.span {c} := le_sup_left
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    rw [eval₂_C] at hp
    exact Ideal.mem_map_of_mem _ (hJ' (H _ hp))
  set a := p.coeff d with ha_def
  have key : ev (∑ k ∈ Finset.range (d + 1), p.coeff k * c ^ k * t ^ (d - k)) = 0 := by
    have h1 : ev t ^ d * p.eval₂ ev x = 0 := by rw [hp, mul_zero]
    rw [eval₂_eq_sum_range, hd, Finset.mul_sum] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [map_mul, map_mul, map_pow, map_pow, ← hx, mul_pow,
      show ev t ^ d = ev t ^ k * ev t ^ (d - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]
    ring
  have hmem := H _ key
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hmem
  have hlow : ∑ k ∈ Finset.range d, p.coeff k * c ^ k * t ^ (d - k) ∈ J :=
    Ideal.sum_mem _ fun k hk => Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ ht _ (Nat.sub_pos_of_lt (Finset.mem_range.1 hk)))
  have had : a * c ^ d ∈ J := (Ideal.add_mem_iff_right _ hlow).1 hmem
  have ha : a ∈ J := by
    rcases hJ.mem_or_mem had with h | h
    · exact h
    · exact absurd (hJ.mem_of_pow_mem _ h) hc
  obtain ⟨h, hh⟩ := H2 a ha
  have e1 := eraseLead_add_C_mul_X_pow p
  rw [leadingCoeff, hd] at e1
  set p' := p.eraseLead + C (h * c) * X ^ (d - 1) with hp'_def
  have hdeg : p'.natDegree < d := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (eraseLead_natDegree_le p) (by omega)
    · exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by omega)
  have hsplit : p = p' - C (h * c) * X ^ (d - 1) + C a * X ^ d := by
    rw [hp'_def]
    conv_lhs => rw [← e1]
    ring
  have hev : p.eraseLead.eval₂ ev x = -(ev a * x ^ d) := by
    have : p.eval₂ ev x = p.eraseLead.eval₂ ev x + ev a * x ^ d := by
      conv_lhs => rw [← e1]
      rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [hp] at this
    linear_combination -this
  have hp' : p'.eval₂ ev x = 0 := by
    rw [hp'_def, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, hev, map_mul, hh, ← hx]
    have hx' : x ^ d = x * x ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd0]
    rw [hx']
    ring
  have ih' := ih _ hdeg p' rfl hp'
  rw [hsplit]
  refine Ideal.add_mem _ (Ideal.sub_mem _ ih' ?_) ?_
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c))))
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ' ha))

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelMembership
