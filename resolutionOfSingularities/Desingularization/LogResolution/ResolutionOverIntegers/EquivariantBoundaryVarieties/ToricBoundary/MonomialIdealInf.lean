import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ClassModUnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime] {FF : S}

theorem monomialOrZero_eq_monomial_of_mem {T : Type u} [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {a : Fin r → ℤ} (ha : a ∈ Q) :
    monomialOrZero k Q T a = monomial k Q T ⟨a, ha⟩ := by
  unfold monomialOrZero; rw [dif_pos ha]

theorem monomialIdeal_inf_eq (H : FlatToricBoundaryHypotheses k Q p S z FF) {E E' : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E)
    (hE' : IsMonoidIdeal Q E') :
    monomialIdeal k Q (LocalizationQuotient z FF) E ⊓ monomialIdeal k Q (LocalizationQuotient z FF) E' = monomialIdeal k Q (LocalizationQuotient z FF) (E ∩ E') := by
  have := H.flat
  refine le_antisymm ?_ (le_inf (monomialIdeal_mono k Q Set.inter_subset_left) (monomialIdeal_mono k Q Set.inter_subset_right))
  intro y hy
  obtain ⟨h1, h2⟩ := Ideal.mem_inf.mp hy
  obtain ⟨a', rfl⟩ := exists_algebraMap_eq y
  rw [algebraMap_mem_monomialIdeal_iff, mem_sup_span_singleton_iff] at h1 h2
  obtain ⟨a, ha, s1, e1⟩ := h1
  obtain ⟨b, hb, s2, e2⟩ := h2
  have hd : algebraMap S (LocalizationAt z) FF * (s2 - s1) ∈ monomialIdeal k Q (LocalizationAt z) (E ∪ E') := by
    have e : algebraMap S (LocalizationAt z) FF * (s2 - s1) = a - b := by linear_combination e1 - e2
    rw [e, monomialIdeal_union]; exact sub_mem (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hb)
  have hd2 := mem_monomialIdeal_of_mul_mem H _ (isMonoidIdeal_union Q hE hE') _ hd
  rw [monomialIdeal_union] at hd2
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp hd2
  have hw : a - algebraMap S (LocalizationAt z) FF * e ∈ monomialIdeal k Q (LocalizationAt z) E ⊓ monomialIdeal k Q (LocalizationAt z) E' := by
    refine Ideal.mem_inf.mpr ⟨sub_mem ha (Ideal.mul_mem_left _ _ he), ?_⟩
    have ee : a - algebraMap S (LocalizationAt z) FF * e = b + algebraMap S (LocalizationAt z) FF * e' := by
      linear_combination -e1 + e2 - algebraMap S (LocalizationAt z) FF * hee
    rw [ee]; exact add_mem hb (Ideal.mul_mem_left _ _ he')
  rw [monomialIdeal_inf k Q hE hE'] at hw
  rw [algebraMap_mem_monomialIdeal_iff, mem_sup_span_singleton_iff]
  exact ⟨a - algebraMap S (LocalizationAt z) FF * e, hw, e + s1, by linear_combination e1⟩

theorem monomial_mul_mem_monomialIdeal_iff (H : FlatToricBoundaryHypotheses k Q p S z FF) {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (q : Q)
    (f : LocalizationQuotient z FF) : monomial k Q (LocalizationQuotient z FF) q * f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔
      f ∈ monomialIdeal k Q (LocalizationQuotient z FF) {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E} := by
  have := H.flat
  constructor
  · intro hf
    obtain ⟨g, rfl⟩ := exists_algebraMap_eq f
    rw [monomial_localizationQuotient, ← map_mul, algebraMap_mem_monomialIdeal_iff, mem_sup_span_singleton_iff] at hf
    obtain ⟨m, hm, s, hms⟩ := hf
    set EQ : Set (Fin r → ℤ) := {a | ∃ c ∈ Q, a = (q : Fin r → ℤ) + c} with hEQdef
    have hEQ : IsMonoidIdeal Q EQ :=
      ⟨by rintro a ⟨c, hc, rfl⟩; exact Q.add_mem q.2 hc,
       by rintro a ⟨c, hc, rfl⟩ b hb; exact ⟨c + b, Q.add_mem hc hb, by abel⟩⟩
    have hs1 : algebraMap S (LocalizationAt z) FF * s ∈ monomialIdeal k Q (LocalizationAt z) (E ∪ EQ) := by
      have e : algebraMap S (LocalizationAt z) FF * s = monomial k Q (LocalizationAt z) q * g - m := by linear_combination -hms
      rw [e, monomialIdeal_union]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal k Q q ⟨0, Q.zero_mem, by simp⟩)))
        (Ideal.mem_sup_left hm)
    have hs2 := mem_monomialIdeal_of_mul_mem H _ (isMonoidIdeal_union Q hE hEQ) s hs1
    rw [monomialIdeal_union] at hs2
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.mp hs2
    have hwl : monomialIdeal k Q (LocalizationAt z) EQ ≤ Ideal.span {monomial k Q (LocalizationAt z) q} := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ⟨c, hc, ha⟩, rfl⟩
      have ea : a = q + ⟨c, hc⟩ := Subtype.ext ha
      rw [ea, ← monomial_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hwl hw)
    have h1 : monomial k Q (LocalizationAt z) q * (g - algebraMap S (LocalizationAt z) FF * t) ∈ monomialIdeal k Q (LocalizationAt z) E := by
      have ee : monomial k Q (LocalizationAt z) q * (g - algebraMap S (LocalizationAt z) FF * t) = m + algebraMap S (LocalizationAt z) FF * e := by
        linear_combination hms
      rw [ee]; exact add_mem hm (Ideal.mul_mem_left _ _ he)
    have h2 := mem_monomialIdeal_shift_of_monomial_mul_mem_of_flat k Q hE q _ h1
    rw [algebraMap_mem_monomialIdeal_iff, mem_sup_span_singleton_iff]
    exact ⟨g - algebraMap S (LocalizationAt z) FF * t, h2, t, by ring⟩
  · intro hf
    refine mul_mem_of_mem_span _ _ _ ?_ f hf
    rintro _ ⟨b, hb, rfl⟩
    rw [monomial_mul]
    exact monomial_mem_monomialIdeal k Q _ hb.2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
