import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotient
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

def divisorsModFace {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (c : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {x | x ∈ Q ∧ ∃ b ∈ Q, ∃ f ∈ F, x + b = c + f}

def nonDivisorsModFace {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (c : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {x | x ∈ Q ∧ x ∉ divisorsModFace Q F c}

theorem isMonoidIdeal_nonDivisorsModFace {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (c : Fin r → ℤ) :
    IsMonoidIdeal Q (nonDivisorsModFace Q F c) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  rintro x ⟨hxQ, hx⟩ b' hb'
  refine ⟨Q.add_mem hxQ hb', ?_⟩
  rintro ⟨-, b, hb, f, hf, he⟩
  exact hx ⟨hxQ, b' + b, Q.add_mem hb' hb, f, hf, by rw [← he]; abel⟩

theorem isMonoidIdeal_union {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {E E' : Set (Fin r → ℤ)}
    (h : IsMonoidIdeal Q E) (h' : IsMonoidIdeal Q E') : IsMonoidIdeal Q (E ∪ E') := by
  refine ⟨Set.union_subset h.1 h'.1, ?_⟩
  rintro a (ha | ha) b hb
  · exact Or.inl (h.2 a ha b hb)
  · exact Or.inr (h'.2 a ha b hb)

theorem eq_of_sub_mem_faceGroup_of_isAntichainModFace {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)} (hF : IsFaceOfSaturated Q F)
    {s : Finset (Fin r → ℤ)} (hs : IsAntichainModFace Q F s) : ∀ q ∈ s, ∀ q' ∈ s, q - q' ∈ faceGroup F → q = q' := by
  rintro q hq q' hq' ⟨f1, hf1, f2, hf2, he⟩
  refine (hs q' hq' q hq ⟨f1, hF.sub _ hf1, f2, hf2, ?_⟩).symm
  rw [← he]; abel

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomialOrZero_add (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {a b : Fin r → ℤ}
    (ha : a ∈ Q) (hb : b ∈ Q) : monomialOrZero k Q T (a + b) = monomialOrZero k Q T a * monomialOrZero k Q T b := by
  rw [monomialOrZero_eq_monomial_of_mem T ha, monomialOrZero_eq_monomial_of_mem T hb, monomialOrZero_eq_monomial_of_mem T (Q.add_mem ha hb)]
  exact monomial_add T ⟨a, ha⟩ ⟨b, hb⟩

theorem monomialOrZero_mem_monomialIdeal_iff (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) {E : Set (Fin r → ℤ)}
    (hE : IsMonoidIdeal Q E) {a : Fin r → ℤ} (ha : a ∈ Q) :
    monomialOrZero k Q (LocalizationQuotient z FF) a ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔ ∃ f ∈ unitFace k Q S z, a + f ∈ E := by
  rw [monomialOrZero_eq_monomial_of_mem _ ha]; exact (hA Q p S z FF hyp).2.1 E hE ⟨a, ha⟩

theorem sum_mul_sum_monomialOrZero (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T]
    {A B : Finset (Fin r → ℤ)} (hAQ : ↑A ⊆ (Q : Set (Fin r → ℤ))) (hBQ : ↑B ⊆ (Q : Set (Fin r → ℤ)))
    (h h' : (Fin r → ℤ) → T) :
    (∑ q ∈ A, monomialOrZero k Q T q * h q) * (∑ q' ∈ B, monomialOrZero k Q T q' * h' q') =
      ∑ q ∈ A, ∑ q' ∈ B, monomialOrZero k Q T (q + q') * (h q * h' q') := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun q' hq' => ?_))
  rw [monomialOrZero_add T (hAQ hq) (hBQ hq')]; ring

theorem sum_mul_sum_not_mem_monomialIdeal_union (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF)
    {A B : Finset (Fin r → ℤ)} (hAQ : ↑A ⊆ (Q : Set (Fin r → ℤ))) (hBQ : ↑B ⊆ (Q : Set (Fin r → ℤ)))
    (h h' : (Fin r → ℤ) → LocalizationQuotient z FF) (hh : ∀ q ∈ A, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    (hh' : ∀ q ∈ B, h' q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    {a0 b0 : Fin r → ℤ} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) {E0 : Set (Fin r → ℤ)} (hE0 : IsMonoidIdeal Q E0)
    (hc : ∀ f ∈ unitFace k Q S z, a0 + b0 + f ∉ E0)
    (hpair : ∀ q ∈ A, ∀ q' ∈ B, (q = a0 ∧ q' = b0) ∨ q + q' ∈ E0 ∨
      q + q' ∉ divisorsModFace Q (unitFace k Q S z) (a0 + b0)) :
    (∑ q ∈ A, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) * (∑ q' ∈ B, monomialOrZero k Q (LocalizationQuotient z FF) q' * h' q') ∉
      monomialIdeal k Q (LocalizationQuotient z FF) (E0 ∪ nonDivisorsModFace Q (unitFace k Q S z) (a0 + b0)) := by
  classical
  set F := unitFace k Q S z with hFdef
  set c := a0 + b0 with hcdef
  set E := E0 ∪ nonDivisorsModFace Q F c with hEdef
  have hE : IsMonoidIdeal Q E := isMonoidIdeal_union hE0 (isMonoidIdeal_nonDivisorsModFace Q F c)
  have hcQ : c ∈ Q := Q.add_mem (hAQ ha0) (hBQ hb0)
  have hterm : ∀ q ∈ A, ∀ q' ∈ B, ¬(q = a0 ∧ q' = b0) →
      monomialOrZero k Q (LocalizationQuotient z FF) (q + q') * (h q * h' q') ∈ monomialIdeal k Q (LocalizationQuotient z FF) E := by
    intro q hq q' hq' hne
    have hqq : q + q' ∈ Q := Q.add_mem (hAQ hq) (hBQ hq')
    have hmem : q + q' ∈ E := by
      rcases hpair q hq q' hq' with h1 | h1 | h1
      · exact absurd h1 hne
      · exact Or.inl h1
      · exact Or.inr ⟨hqq, h1⟩
    rw [monomialOrZero_eq_monomial_of_mem _ hqq]
    exact Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal _ ⟨q + q', hqq⟩ hmem)
  intro hP
  rw [sum_mul_sum_monomialOrZero _ hAQ hBQ] at hP
  have hq0 : Ideal.Quotient.mk (monomialIdeal k Q (LocalizationQuotient z FF) E) (monomialOrZero k Q (LocalizationQuotient z FF) c * (h a0 * h' b0)) = 0 := by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hP
    let qmk := (Ideal.Quotient.mk (monomialIdeal k Q (LocalizationQuotient z FF) E))
    rw [qmk.map_finsetSum, Finset.sum_eq_single a0] at h0
    · rw [qmk.map_finsetSum, Finset.sum_eq_single b0] at h0
      · exact h0
      · intro q' hq' hne
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hterm a0 ha0 q' hq' (fun h2 => hne h2.2))
      · intro hn; exact absurd hb0 hn
    · intro q hq hne
      rw [qmk.map_finsetSum]
      exact Finset.sum_eq_zero (fun q' hq' =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (hterm q hq q' hq' (fun h2 => hne h2.1)))
    · intro hn; exact absurd ha0 hn
  have hT : monomialOrZero k Q (LocalizationQuotient z FF) c * (h a0 * h' b0) ∈ monomialIdeal k Q (LocalizationQuotient z FF) E :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq0
  have hprod : h a0 * h' b0 ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z) := by
    intro hm
    rcases (monomialIdeal_nonUnitExponents_isPrime hyp).mem_or_mem hm with hm | hm
    · exact hh a0 ha0 hm
    · exact hh' b0 hb0 hm
  have h4 := ((hA Q p S z FF hyp).2.2.2 E hE {c} (fun _ => h a0 * h' b0)
    (by simpa using hcQ) (by intro x hx y hy _; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
    (by intro x _; exact hprod)).mp (by rw [Finset.sum_singleton]; exact hT)
  obtain ⟨f, hf, hcf⟩ := (monomialOrZero_mem_monomialIdeal_iff hA hyp hE hcQ).mp (h4 c (Finset.mem_singleton_self c))
  rcases hcf with hcf | ⟨_, hcf⟩
  · exact hc f hf hcf
  · exact hcf ⟨Q.add_mem hcQ hf.1, 0, Q.zero_mem, f, hf, by rw [add_zero]⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
