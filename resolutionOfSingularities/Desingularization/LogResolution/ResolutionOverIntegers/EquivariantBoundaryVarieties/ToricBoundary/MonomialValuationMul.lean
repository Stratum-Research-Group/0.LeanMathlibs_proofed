import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialValuationSuperlevel
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomialValuation_eq_top_iff (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ) (f : LocalizationQuotient z FF) :
    monomialValuation hyp lam f = ⊤ ↔ f = 0 := by
  classical
  by_cases hf : f = 0
  · rw [hf, monomialValuation_zero]; simp
  · unfold monomialValuation
    rw [if_neg hf]
    obtain ⟨h, hsQ, hsa, hh, hfe⟩ := Classical.choose_spec (exists_isAntichainModFace_monomial_expansion hyp f)
    obtain ⟨q, hq⟩ := nonempty_of_eq_sum_monomialOrZero_of_ne_zero hf hfe
    refine ⟨fun htop => ?_, fun h0 => absurd h0 hf⟩
    have hle := Finset.inf_le (f := fun q => ((lam q : ℤ) : WithTop ℤ)) hq
    rw [htop, top_le_iff] at hle
    exact absurd hle WithTop.coe_ne_top

theorem min_le_monomialValuation_add (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (hlamF : ∀ q ∈ unitFace k Q S z, lam q = 0) (f g : LocalizationQuotient z FF) :
    min (monomialValuation hyp lam f) (monomialValuation hyp lam g) ≤ monomialValuation hyp lam (f + g) := by
  refine le_of_forall_coe_le_imp_coe_le _ _ (fun t ht => ?_)
  rw [le_min_iff] at ht
  rw [← mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF]
  exact add_mem ((mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF f t).mpr ht.1)
    ((mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF g t).mpr ht.2)

theorem monomialValuation_mul (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (hlamF : ∀ q ∈ unitFace k Q S z, lam q = 0) (f g : LocalizationQuotient z FF) :
    monomialValuation hyp lam (f * g) = monomialValuation hyp lam f + monomialValuation hyp lam g := by
  classical
  by_cases hf : f = 0
  · rw [hf, zero_mul, monomialValuation_zero, top_add]
  by_cases hg : g = 0
  · rw [hg, mul_zero, monomialValuation_zero, add_top]
  have hF := isFaceOfSaturated_unitFace hyp
  set F := unitFace k Q S z with hFdef
  obtain ⟨A, h, hAQ, hAa, hAh, hfe⟩ := exists_isAntichainModFace_monomial_expansion hyp f
  obtain ⟨B, h', hBQ, hBa, hBh, hge⟩ := exists_isAntichainModFace_monomial_expansion hyp g
  obtain ⟨x0, hx0, hxmin⟩ := Finset.exists_min_image A lam (nonempty_of_eq_sum_monomialOrZero_of_ne_zero hf hfe)
  obtain ⟨y0, hy0, hymin⟩ := Finset.exists_min_image B lam (nonempty_of_eq_sum_monomialOrZero_of_ne_zero hg hge)
  have hvf : monomialValuation hyp lam f = ((lam x0 : ℤ) : WithTop ℤ) := by
    rw [hfe, monomialValuation_sum_eq_inf hA hyp lam hlam0 hlamF hAQ hAa hAh]
    exact le_antisymm (Finset.inf_le hx0)
      (Finset.le_inf (fun q hq => WithTop.coe_le_coe.mpr (hxmin q hq)))
  have hvg : monomialValuation hyp lam g = ((lam y0 : ℤ) : WithTop ℤ) := by
    rw [hge, monomialValuation_sum_eq_inf hA hyp lam hlam0 hlamF hBQ hBa hBh]
    exact le_antisymm (Finset.inf_le hy0)
      (Finset.le_inf (fun q hq => WithTop.coe_le_coe.mpr (hymin q hq)))
  have hlow : f * g ∈ monomialIdeal k Q (LocalizationQuotient z FF) (superlevelSet Q lam (lam x0 + lam y0)) := by
    rw [hfe, hge, sum_mul_sum_monomialOrZero _ hAQ hBQ]
    refine Ideal.sum_mem _ (fun q hq => Ideal.sum_mem _ (fun q' hq' => Ideal.mul_mem_right _ _ ?_))
    have hqq := Q.add_mem (hAQ hq) (hBQ hq')
    rw [monomialOrZero_eq_monomial_of_mem _ hqq]
    exact monomial_mem_monomialIdeal _ ⟨_, hqq⟩ ⟨hqq, by rw [map_add]; exact add_le_add (hxmin q hq) (hymin q' hq')⟩
  have hup : f * g ∉ monomialIdeal k Q (LocalizationQuotient z FF) (superlevelSet Q lam (lam x0 + lam y0 + 1)) := by
    obtain ⟨C, hC, htot⟩ := exists_total_isSeparatingCone hF
    obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot (A.filter (fun q => lam q = lam x0))
      ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
    obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot (B.filter (fun q => lam q = lam y0))
      ⟨y0, Finset.mem_filter.mpr ⟨hy0, rfl⟩⟩
    have ha0' := Finset.mem_filter.mp ha0
    have hb0' := Finset.mem_filter.mp hb0
    have hA0H : ∀ q ∈ A.filter (fun q => lam q = lam x0), ∀ q' ∈ A.filter (fun q => lam q = lam x0),
        q - q' ∈ faceGroup F → q = q' := fun q hq q' hq' =>
      eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1
    have hB0H : ∀ q ∈ B.filter (fun q => lam q = lam y0), ∀ q' ∈ B.filter (fun q => lam q = lam y0),
        q - q' ∈ faceGroup F → q = q' := fun q hq q' hq' =>
      eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1
    have hpair : ∀ q ∈ A, ∀ q' ∈ B, (q = a0 ∧ q' = b0) ∨ q + q' ∈ superlevelSet Q lam (lam x0 + lam y0 + 1) ∨
        q + q' ∉ divisorsModFace Q F (a0 + b0) := by
      intro q hq q' hq'
      by_cases hl : lam x0 + lam y0 + 1 ≤ lam (q + q')
      · exact Or.inr (Or.inl ⟨Q.add_mem (hAQ hq) (hBQ hq'), hl⟩)
      · by_cases hd : q + q' ∈ divisorsModFace Q F (a0 + b0)
        · left
          have h1 := hxmin q hq
          have h2 := hymin q' hq'
          rw [map_add] at hl
          have hq0 : q ∈ A.filter (fun q => lam q = lam x0) :=
            Finset.mem_filter.mpr ⟨hq, by omega⟩
          have hq0' : q' ∈ B.filter (fun q => lam q = lam y0) :=
            Finset.mem_filter.mpr ⟨hq', by omega⟩
          exact eq_and_eq_of_add_dvd_add_least hC hF hA0H hB0H ha0 hb0 hma hmb hq0 hq0' hd.2
        · exact Or.inr (Or.inr hd)
    have hc : ∀ f ∈ F, a0 + b0 + f ∉ superlevelSet Q lam (lam x0 + lam y0 + 1) := by
      rintro f hf ⟨-, hle⟩
      rw [map_add, map_add, hlamF f hf, ha0'.2, hb0'.2] at hle; omega
    have hk := sum_mul_sum_not_mem_monomialIdeal_union hA hyp hAQ hBQ h h' hAh hBh ha0'.1 hb0'.1 (isMonoidIdeal_superlevelSet lam hlam0 _) hc hpair
    rw [hfe, hge]
    exact fun hm => hk (monomialIdeal_mono _ Set.subset_union_left hm)
  have h1 := (mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF (f * g) (lam x0 + lam y0)).mp hlow
  have h2 : ¬ (((lam x0 + lam y0 + 1 : ℤ)) : WithTop ℤ) ≤ monomialValuation hyp lam (f * g) :=
    fun h => hup ((mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF _ _).mpr h)
  rw [hvf, hvg]
  generalize monomialValuation hyp lam (f * g) = w at h1 h2 ⊢
  induction w using WithTop.recTopCoe with
  | top => exact absurd le_top h2
  | coe m =>
    rw [WithTop.coe_le_coe] at h1 h2
    rw [← WithTop.coe_add]
    congr 1
    omega

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
