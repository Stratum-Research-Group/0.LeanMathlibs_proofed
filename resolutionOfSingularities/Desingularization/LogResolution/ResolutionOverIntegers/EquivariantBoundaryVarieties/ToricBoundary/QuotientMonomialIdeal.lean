import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialIdealInf
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime] {FF : S}

theorem sum_mem_monomialIdeal_iff_of_isAntichainModFace (H : FlatToricBoundaryHypotheses k Q p S z FF) (E : Set (Fin r → ℤ)) (hE : IsMonoidIdeal Q E)
    (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LocalizationQuotient z FF) (hsQ : (↑s ⊆ (Q : Set (Fin r → ℤ))))
    (hA : IsAntichainModFace Q (unitFace k Q S z) s) (hh : ∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) :
    ((∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔
      ∀ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q ∈ monomialIdeal k Q (LocalizationQuotient z FF) E) := by
  classical
  constructor
  swap
  · intro hall
    exact Ideal.sum_mem _ (fun q hq => Ideal.mul_mem_right _ _ (hall q hq))
  intro hsum q0 hq0
  by_contra hcon
  have hq0Q : q0 ∈ Q := hsQ hq0
  rw [monomialOrZero_eq_monomial_of_mem hq0Q] at hcon
  have hno : ∀ f ∈ unitFace k Q S z, q0 + f ∉ E :=
    fun f hf hqf => hcon ((monomial_mem_monomialIdeal_iff H E hE ⟨q0, hq0Q⟩).mpr ⟨f, hf, hqf⟩)
  set EA : Set (Fin r → ℤ) := {a | ∃ q ∈ s, ∃ c ∈ Q, a = q + c} with hEAdef
  have hEA : IsMonoidIdeal Q EA :=
    ⟨by rintro a ⟨q, hq, c, hc, rfl⟩; exact Q.add_mem (hsQ hq) hc,
     by rintro a ⟨q, hq, c, hc, rfl⟩ b hb; exact ⟨q, hq, c + b, Q.add_mem hc hb, by abel⟩⟩
  set E1 : Set (Fin r → ℤ) :=
    {a | a ∈ EA ∧ ¬ ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = q0 + f2} with hE1def
  have hE1 : IsMonoidIdeal Q E1 := by
    refine ⟨fun a ha => hEA.1 ha.1, ?_⟩
    rintro a ⟨haA, hacl⟩ b hb
    refine ⟨hEA.2 a haA b hb, ?_⟩
    rintro ⟨f1, hf1, f2, hf2, he⟩
    obtain ⟨q', hq', c, hc, rfl⟩ := haA
    have hqq : q' = q0 := hA q' hq' q0 hq0
      ⟨c + b + f1, Q.add_mem (Q.add_mem hc hb) (unitFace_subset hf1), f2, hf2, by linear_combination -he⟩
    subst hqq
    have e : b + (c + f1) = f2 := by linear_combination he
    have hbF : b ∈ unitFace k Q S z :=
      mem_unitFace_of_add_mem_left hb (Q.add_mem hc (unitFace_subset hf1)) (by rw [e]; exact hf2)
    exact hacl ⟨b + f1, add_mem_unitFace hbF hf1, f2, hf2, by linear_combination he⟩
  have hsumA : (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) E1 := by
    have h1 : (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) EA :=
      Ideal.sum_mem _ (fun q hq => by
        rw [monomialOrZero_eq_monomial_of_mem (hsQ hq)]
        exact Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal k Q _ ⟨q, hq, 0, Q.zero_mem, by simp⟩))
    have h2 : (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) (E ∩ EA) := by
      rw [← monomialIdeal_inf_eq H hE hEA]; exact Ideal.mem_inf.mpr ⟨hsum, h1⟩
    refine monomialIdeal_mono k Q ?_ h2
    rintro a ⟨haE, haA⟩
    refine ⟨haA, ?_⟩
    rintro ⟨f1, hf1, f2, hf2, he⟩
    exact hno f2 hf2 (by rw [← he]; exact hE.2 a haE f1 (unitFace_subset hf1))
  have hrest : (∑ q ∈ s.erase q0, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) E1 := by
    refine Ideal.sum_mem _ (fun q hq => ?_)
    obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
    rw [monomialOrZero_eq_monomial_of_mem (hsQ hqs)]
    refine Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal k Q _ ⟨⟨q, hqs, 0, Q.zero_mem, by simp⟩, ?_⟩)
    rintro ⟨f1, hf1, f2, hf2, he⟩
    exact hne (hA q hqs q0 hq0 ⟨f1, unitFace_subset hf1, f2, hf2, by linear_combination -he⟩)
  have hterm : monomial k Q (LocalizationQuotient z FF) ⟨q0, hq0Q⟩ * h q0 ∈ monomialIdeal k Q (LocalizationQuotient z FF) E1 := by
    have e := Finset.add_sum_erase s (fun q => monomialOrZero k Q (LocalizationQuotient z FF) q * h q) hq0
    have e2 : monomial k Q (LocalizationQuotient z FF) ⟨q0, hq0Q⟩ * h q0 = (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) -
        (∑ q ∈ s.erase q0, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) := by
      rw [← e, monomialOrZero_eq_monomial_of_mem hq0Q]; ring
    rw [e2]; exact sub_mem hsumA hrest
  have h3 := (monomial_mul_mem_monomialIdeal_iff H hE1 ⟨q0, hq0Q⟩ (h q0)).mp hterm
  refine hh q0 hq0 (monomialIdeal_mono k Q ?_ h3)
  intro b hb
  exact ⟨hb.1, fun hbF => hb.2.2 ⟨0, zero_mem_unitFace, b, hbF, by simp⟩⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace

theorem quotientMonomialIdealProperties (k : Type u) [CommRing k] : QuotientMonomialIdealProperties k := by
  intro r Q p S _ _ z _ FF H
  exact ⟨fun E hE x hx => mem_monomialIdeal_of_mul_mem H E hE x hx, fun E hE q => monomial_mem_monomialIdeal_iff H E hE q,
    fun E E' hE hE' => ⟨monomialIdeal_inf_eq H hE hE', fun q f => monomial_mul_mem_monomialIdeal_iff H hE q f⟩,
    fun E hE s h hsQ hA hh => sum_mem_monomialIdeal_iff_of_isAntichainModFace H E hE s h hsQ hA hh⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
