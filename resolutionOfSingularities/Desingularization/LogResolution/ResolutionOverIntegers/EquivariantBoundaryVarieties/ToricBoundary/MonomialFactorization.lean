import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialValuationMul
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem exists_unit_mul_monomial_of_mul_eq_monomial (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (m m' : LocalizationQuotient z FF) (q0 : Q)
    (hmm : m * m' = monomial k Q (LocalizationQuotient z FF) q0) :
    ∃ q : Q, ∃ w : (LocalizationQuotient z FF)ˣ, m = (w : LocalizationQuotient z FF) * monomial k Q (LocalizationQuotient z FF) q := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  set F := unitFace k Q S z with hFdef
  have hne0 : monomial k Q (LocalizationQuotient z FF) q0 ≠ 0 := monomial_ne_zero hA hyp q0
  have hm : m ≠ 0 := fun h => hne0 (by rw [← hmm, h, zero_mul])
  have hm' : m' ≠ 0 := fun h => hne0 (by rw [← hmm, h, mul_zero])
  obtain ⟨A, h, hAQ, hAa, hAh, hfe⟩ := exists_isAntichainModFace_monomial_expansion hyp m
  obtain ⟨B, h', hBQ, hBa, hBh, hge⟩ := exists_isAntichainModFace_monomial_expansion hyp m'
  have hAne := nonempty_of_eq_sum_monomialOrZero_of_ne_zero hm hfe
  have hBne := nonempty_of_eq_sum_monomialOrZero_of_ne_zero hm' hge
  have hup : ∃ a ∈ A, ∃ b ∈ B, ∃ b1 ∈ Q, ∃ f1 ∈ F, (q0 : Fin r → ℤ) + f1 = a + b + b1 := by
    let Es : Set (Fin r → ℤ) := {x | x ∈ Q ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ b1 ∈ Q, ∃ g ∈ F, x + g = a + b + b1}
    have hEs : IsMonoidIdeal Q Es := by
      refine ⟨fun x hx => hx.1, ?_⟩
      rintro x ⟨hxQ, a, ha, b, hb, b1, hb1, g, hg, he⟩ b' hb'
      exact ⟨Q.add_mem hxQ hb', a, ha, b, hb, b1 + b', Q.add_mem hb1 hb', g, hg,
        by rw [← add_assoc, ← he]; abel⟩
    have hmem : monomial k Q (LocalizationQuotient z FF) q0 ∈ monomialIdeal k Q (LocalizationQuotient z FF) Es := by
      rw [← hmm, hfe, hge, sum_mul_sum_monomialOrZero _ hAQ hBQ]
      refine Ideal.sum_mem _ (fun a ha => Ideal.sum_mem _ (fun b hb => Ideal.mul_mem_right _ _ ?_))
      have hab := Q.add_mem (hAQ ha) (hBQ hb)
      rw [monomialOrZero_eq_monomial_of_mem _ hab]
      exact monomial_mem_monomialIdeal _ ⟨_, hab⟩ ⟨hab, a, ha, b, hb, 0, Q.zero_mem, 0, hF.zero, by simp⟩
    obtain ⟨f, hf, ⟨-, a, ha, b, hb, b1, hb1, g, hg, he⟩⟩ := ((hA Q p S z FF hyp).2.1 Es hEs q0).mp hmem
    exact ⟨a, ha, b, hb, b1, hb1, f + g, hF.add _ hf _ hg, by rw [← he]; abel⟩
  obtain ⟨a, ha, b, hb, b1, hb1, f1, hf1, he1⟩ := hup
  have hcone : ∀ C, IsSeparatingCone Q F C → (∀ y, y ∈ C ∨ -y ∈ C) → ∀ a0 ∈ A, ∀ b0 ∈ B,
      (∀ q ∈ A, q - a0 ∈ C) → (∀ q ∈ B, q - b0 ∈ C) →
      a = a0 ∧ b = b0 ∧ ∃ b2 ∈ Q, ∃ f2 ∈ F, (q0 : Fin r → ℤ) + b2 = a0 + b0 + f2 := by
    intro C hC htot a0 ha0 b0 hb0 hma hmb
    have hpair : ∀ q ∈ A, ∀ q' ∈ B, (q = a0 ∧ q' = b0) ∨ q + q' ∈ (∅ : Set (Fin r → ℤ)) ∨
        q + q' ∉ divisorsModFace Q F (a0 + b0) := by
      intro q hq q' hq'
      by_cases hd : q + q' ∈ divisorsModFace Q F (a0 + b0)
      · exact Or.inl (eq_and_eq_of_add_dvd_add_least hC hF (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa) (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa) ha0 hb0 hma hmb hq hq' hd.2)
      · exact Or.inr (Or.inr hd)
    have hk := sum_mul_sum_not_mem_monomialIdeal_union hA hyp hAQ hBQ h h' hAh hBh ha0 hb0 isMonoidIdeal_empty (fun _ _ h => h) hpair
    rw [← hfe, ← hge, hmm] at hk
    have hdiv : (q0 : Fin r → ℤ) ∈ divisorsModFace Q F (a0 + b0) := by
      by_contra hd
      exact hk (monomial_mem_monomialIdeal _ q0 (Or.inr ⟨q0.2, hd⟩))
    obtain ⟨-, b2, hb2, f2, hf2, he2⟩ := hdiv
    have hab : a + b ∈ divisorsModFace Q F (a0 + b0) :=
      ⟨Q.add_mem (hAQ ha) (hBQ hb), b1 + b2, Q.add_mem hb1 hb2, f1 + f2, hF.add _ hf1 _ hf2,
        by linear_combination he2 - he1⟩
    obtain ⟨h1, h2⟩ := eq_and_eq_of_add_dvd_add_least hC hF (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa) (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa) ha0 hb0 hma hmb ha hb hab.2
    exact ⟨h1, h2, b2, hb2, f2, hf2, he2⟩
  have hAs : ∀ a' ∈ A, a' = a := by
    intro a' ha'
    by_contra hne
    have hx : -(a - a') ∉ monoidSubFace Q F := by
      rintro ⟨g, hg, hgQ⟩
      exact hne (hAa a ha a' ha' ⟨_, hgQ, g, hg, by abel⟩).symm
    obtain ⟨C, hC, htot, hxC⟩ := exists_total_isSeparatingCone_mem hF hx
    obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot A hAne
    obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot B hBne
    obtain ⟨rfl, -, -⟩ := hcone C hC htot a0 ha0 b0 hb0 hma hmb
    have : a' - a ∈ faceGroup F := hC.anti _ (hma a' ha') (by rwa [neg_sub])
    exact hne (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa a' ha' a ha this)
  have hBs : ∀ b' ∈ B, b' = b := by
    intro b' hb'
    by_contra hne
    have hx : -(b - b') ∉ monoidSubFace Q F := by
      rintro ⟨g, hg, hgQ⟩
      exact hne (hBa b hb b' hb' ⟨_, hgQ, g, hg, by abel⟩).symm
    obtain ⟨C, hC, htot, hxC⟩ := exists_total_isSeparatingCone_mem hF hx
    obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot A hAne
    obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot B hBne
    obtain ⟨-, rfl, -⟩ := hcone C hC htot a0 ha0 b0 hb0 hma hmb
    have : b' - b ∈ faceGroup F := hC.anti _ (hmb b' hb') (by rwa [neg_sub])
    exact hne (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa b' hb' b hb this)
  have hmA : m = monomialOrZero k Q (LocalizationQuotient z FF) a * h a := by
    rw [hfe, Finset.sum_eq_single a (fun q hq hqa => absurd (hAs q hq) hqa) (fun hn => absurd ha hn)]
  have hmB : m' = monomialOrZero k Q (LocalizationQuotient z FF) b * h' b := by
    rw [hge, Finset.sum_eq_single b (fun q hq hqb => absurd (hBs q hq) hqb) (fun hn => absurd hb hn)]
  obtain ⟨C, hC, htot⟩ := exists_total_isSeparatingCone hF
  obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot A hAne
  obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot B hBne
  obtain ⟨rfl, rfl, b2, hb2, f2, hf2, he2⟩ := hcone C hC htot a0 ha0 b0 hb0 hma hmb
  have hb1F : b1 ∈ F := by
    have hsum : b1 + b2 = f1 + f2 := by linear_combination he2 - he1
    exact hF.face b1 hb1 b2 hb2 (hsum ▸ hF.add _ hf1 _ hf2)
  have hdom := isDomain_localizationQuotient hA hyp
  have hab := Q.add_mem (hAQ ha) (hBQ hb)
  have e1 : monomialOrZero k Q (LocalizationQuotient z FF) (a + b) * (h a * h' b) = monomialOrZero k Q (LocalizationQuotient z FF) q0 := by
    rw [monomialOrZero_add _ (hAQ ha) (hBQ hb), monomialOrZero_eq_monomial_of_mem _ q0.2, ← hmm, hmA, hmB]; ring
  have hcancel : monomialOrZero k Q (LocalizationQuotient z FF) (a + b) * (h a * h' b * monomialOrZero k Q (LocalizationQuotient z FF) f1) =
      monomialOrZero k Q (LocalizationQuotient z FF) (a + b) * monomialOrZero k Q (LocalizationQuotient z FF) b1 := by
    calc monomialOrZero k Q (LocalizationQuotient z FF) (a + b) * (h a * h' b * monomialOrZero k Q (LocalizationQuotient z FF) f1)
        = monomialOrZero k Q (LocalizationQuotient z FF) q0 * monomialOrZero k Q (LocalizationQuotient z FF) f1 := by rw [← e1]; ring
      _ = monomialOrZero k Q (LocalizationQuotient z FF) (q0 + f1) := (monomialOrZero_add _ q0.2 (hF.sub _ hf1)).symm
      _ = monomialOrZero k Q (LocalizationQuotient z FF) (a + b + b1) := by rw [he1]
      _ = monomialOrZero k Q (LocalizationQuotient z FF) (a + b) * monomialOrZero k Q (LocalizationQuotient z FF) b1 := monomialOrZero_add _ hab hb1
  have hne : monomialOrZero k Q (LocalizationQuotient z FF) (a + b) ≠ 0 := by
    rw [monomialOrZero_eq_monomial_of_mem _ hab]; exact monomial_ne_zero hA hyp _
  have hu : IsUnit (h a * h' b * monomialOrZero k Q (LocalizationQuotient z FF) f1) := by
    rw [mul_left_cancel₀ hne hcancel, monomialOrZero_eq_monomial_of_mem _ hb1]
    exact isUnit_monomial_of_mem_unitFace (FF := FF) ⟨b1, hb1⟩ hb1F
  have hua : IsUnit (h a) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
  refine ⟨⟨a, hAQ ha⟩, hua.unit, ?_⟩
  rw [hmA, IsUnit.unit_spec, monomialOrZero_eq_monomial_of_mem _ (hAQ ha), mul_comm]

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
