import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
universe u

def weightLtSet {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (W : (Fin r → ℤ) → ℝ) (t : ℝ) : Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ W q < t}

theorem isMonoidIdeal_weightLtSet {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (W : (Fin r → ℤ) → ℝ)
    (hpos : ∀ q ∈ Q, 0 < W q) (hle : ∀ q ∈ Q, W q ≤ 1) (hmul : ∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b)
    (t : ℝ) : IsMonoidIdeal Q (weightLtSet Q W t) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  rintro a ⟨haQ, ha⟩ b hb
  refine ⟨Q.add_mem haQ hb, ?_⟩
  rw [hmul a haQ b hb]
  have h1 := hle b hb
  have h2 := hpos a haQ
  nlinarith

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem mul_not_mem_monomialIdeal_weightLtSet_mul (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (W : (Fin r → ℤ) → ℝ)
    (hpos : ∀ q ∈ Q, 0 < W q) (hle : ∀ q ∈ Q, W q ≤ 1) (hWeightOneOnFace : ∀ q ∈ unitFace k Q S z, W q = 1)
    (hmul : ∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b)
    {A B : Finset (Fin r → ℤ)} {h h' : (Fin r → ℤ) → LocalizationQuotient z FF}
    (hAQ : ↑A ⊆ (Q : Set (Fin r → ℤ))) (hAa : IsAntichainModFace Q (unitFace k Q S z) A)
    (hAh : ∀ q ∈ A, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    (hBQ : ↑B ⊆ (Q : Set (Fin r → ℤ))) (hBa : IsAntichainModFace Q (unitFace k Q S z) B)
    (hBh : ∀ q ∈ B, h' q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    {x0 y0 : Fin r → ℤ} (hx0 : x0 ∈ A) (hxmax : ∀ q ∈ A, W q ≤ W x0)
    (hy0 : y0 ∈ B) (hymax : ∀ q ∈ B, W q ≤ W y0) :
    (∑ q ∈ A, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) * (∑ q' ∈ B, monomialOrZero k Q (LocalizationQuotient z FF) q' * h' q') ∉
      monomialIdeal k Q (LocalizationQuotient z FF) (weightLtSet Q W (W x0 * W y0)) := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  set F := unitFace k Q S z with hFdef
  obtain ⟨C, hC, htot⟩ := exists_total_isSeparatingCone hF
  obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot (A.filter (fun q => W q = W x0))
    ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
  obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot (B.filter (fun q => W q = W y0))
    ⟨y0, Finset.mem_filter.mpr ⟨hy0, rfl⟩⟩
  have ha0' := Finset.mem_filter.mp ha0
  have hb0' := Finset.mem_filter.mp hb0
  have hA0H : ∀ q ∈ A.filter (fun q => W q = W x0), ∀ q' ∈ A.filter (fun q => W q = W x0),
      q - q' ∈ faceGroup F → q = q' := fun q hq q' hq' =>
    eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1
  have hB0H : ∀ q ∈ B.filter (fun q => W q = W y0), ∀ q' ∈ B.filter (fun q => W q = W y0),
      q - q' ∈ faceGroup F → q = q' := fun q hq q' hq' =>
    eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1
  have hpair : ∀ q ∈ A, ∀ q' ∈ B, (q = a0 ∧ q' = b0) ∨ q + q' ∈ weightLtSet Q W (W x0 * W y0) ∨
      q + q' ∉ divisorsModFace Q F (a0 + b0) := by
    intro q hq q' hq'
    have hqQ := hAQ hq
    have hqQ' := hBQ hq'
    by_cases hl : W (q + q') < W x0 * W y0
    · exact Or.inr (Or.inl ⟨Q.add_mem hqQ hqQ', hl⟩)
    · by_cases hd : q + q' ∈ divisorsModFace Q F (a0 + b0)
      · left
        rw [hmul q hqQ q' hqQ'] at hl
        have h1 := hxmax q hq
        have h2 := hymax q' hq'
        have p1 := hpos q hqQ
        have p2 := hpos q' hqQ'
        have e1 : W q = W x0 := by
          by_contra hne
          have hlt : W q < W x0 := lt_of_le_of_ne h1 hne
          apply hl
          calc W q * W q' < W x0 * W q' := mul_lt_mul_of_pos_right hlt p2
            _ ≤ W x0 * W y0 := mul_le_mul_of_nonneg_left h2 (le_trans p1.le h1)
        have e2 : W q' = W y0 := by
          by_contra hne
          have hlt : W q' < W y0 := lt_of_le_of_ne h2 hne
          apply hl
          calc W q * W q' < W q * W y0 := mul_lt_mul_of_pos_left hlt p1
            _ = W x0 * W y0 := by rw [e1]
        have hq0 : q ∈ A.filter (fun q => W q = W x0) := Finset.mem_filter.mpr ⟨hq, e1⟩
        have hq0' : q' ∈ B.filter (fun q => W q = W y0) := Finset.mem_filter.mpr ⟨hq', e2⟩
        exact eq_and_eq_of_add_dvd_add_least hC hF hA0H hB0H ha0 hb0 hma hmb hq0 hq0' hd.2
      · exact Or.inr (Or.inr hd)
  have hc : ∀ f ∈ F, a0 + b0 + f ∉ weightLtSet Q W (W x0 * W y0) := by
    rintro f hf ⟨-, hlt⟩
    have hfQ := hF.sub f hf
    have ha0Q := hAQ ha0'.1
    have hb0Q := hBQ hb0'.1
    rw [hmul _ (Q.add_mem ha0Q hb0Q) f hfQ, hmul a0 ha0Q b0 hb0Q, hWeightOneOnFace f hf, ha0'.2, hb0'.2,
      mul_one] at hlt
    exact lt_irrefl _ hlt
  have hk := sum_mul_sum_not_mem_monomialIdeal_union hA hyp hAQ hBQ h h' hAh hBh ha0'.1 hb0'.1
    (isMonoidIdeal_weightLtSet W hpos hle hmul _) hc hpair
  exact fun hm => hk (monomialIdeal_mono _ Set.subset_union_left hm)

theorem exists_mul_weight_le_of_mul_eq_sum (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (W : (Fin r → ℤ) → ℝ)
    (hpos : ∀ q ∈ Q, 0 < W q) (hle : ∀ q ∈ Q, W q ≤ 1) (hWeightOneOnFace : ∀ q ∈ unitFace k Q S z, W q = 1)
    (hmul : ∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b)
    {A B D : Finset (Fin r → ℤ)} {h h' h'' : (Fin r → ℤ) → LocalizationQuotient z FF}
    (hAQ : ↑A ⊆ (Q : Set (Fin r → ℤ))) (hAa : IsAntichainModFace Q (unitFace k Q S z) A)
    (hAh : ∀ q ∈ A, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    (hBQ : ↑B ⊆ (Q : Set (Fin r → ℤ))) (hBa : IsAntichainModFace Q (unitFace k Q S z) B)
    (hBh : ∀ q ∈ B, h' q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    (hDQ : ↑D ⊆ (Q : Set (Fin r → ℤ))) (hDa : IsAntichainModFace Q (unitFace k Q S z) D)
    (hDh : ∀ q ∈ D, h'' q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z))
    (hprod : (∑ q ∈ A, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) * (∑ q' ∈ B, monomialOrZero k Q (LocalizationQuotient z FF) q' * h' q') =
      ∑ q ∈ D, monomialOrZero k Q (LocalizationQuotient z FF) q * h'' q)
    {x0 y0 : Fin r → ℤ} (hx0 : x0 ∈ A) (hxmax : ∀ q ∈ A, W q ≤ W x0)
    (hy0 : y0 ∈ B) (hymax : ∀ q ∈ B, W q ≤ W y0) :
    ∃ q ∈ D, W x0 * W y0 ≤ W q := by
  by_contra hne
  push Not at hne
  apply mul_not_mem_monomialIdeal_weightLtSet_mul hA hyp W hpos hle hWeightOneOnFace hmul hAQ hAa hAh hBQ hBa hBh hx0 hxmax hy0 hymax
  rw [hprod]
  have hE := isMonoidIdeal_weightLtSet W hpos hle hmul (W x0 * W y0)
  refine ((hA Q p S z FF hyp).2.2.2 _ hE D h'' hDQ hDa hDh).2 (fun q hq => ?_)
  rw [monomialOrZero_eq_monomial_of_mem _ (hDQ hq)]
  exact monomial_mem_monomialIdeal _ ⟨q, hDQ hq⟩ ⟨hDQ hq, hne q hq⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
