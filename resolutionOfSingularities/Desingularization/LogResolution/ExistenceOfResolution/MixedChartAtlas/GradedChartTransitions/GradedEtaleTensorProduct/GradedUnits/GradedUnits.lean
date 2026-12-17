import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.GradedUnits
section

open DirectSum

section

variable {ι S : Type*} [DecidableEq ι] [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.mul_apply_sub_mem [AddMonoid ι] (𝒜 : ι → AddSubgroup S) [SetLike.GradedMonoid 𝒜]
    (x y : ⨁ i, 𝒜 i) (J : Ideal S) (a b : ι)
    (h : ∀ d e, d + e = a + b → (d, e) ≠ (a, b) → (x d : S) * (y e : S) ∈ J) :
    (((x * y) (a + b) : 𝒜 (a + b)) : S) - (x a : S) * (y b : S) ∈ J := by
  classical
  rw [coe_mul_apply]
  by_cases hab : (a, b) ∈ (x.support ×ˢ y.support).filter (fun ij : ι × ι => ij.1 + ij.2 = a + b)
  · rw [← Finset.add_sum_erase _ _ hab, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun p hp => ?_
    obtain ⟨hne, hpF⟩ := Finset.mem_erase.1 hp
    exact h p.1 p.2 (Finset.mem_filter.1 hpF).2 hne
  · have hz : (x a : S) * (y b : S) = 0 := by
      simp only [Finset.mem_filter, Finset.mem_product, DFinsupp.mem_support_iff, and_true, not_and,
        not_not] at hab
      by_cases ha : x a = 0
      · simp [ha]
      · simp [hab ha]
    rw [hz, sub_zero]
    refine Ideal.sum_mem _ fun p hp => ?_
    exact h p.1 p.2 (Finset.mem_filter.1 hp).2 (fun hpe => hab (hpe ▸ hp))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.exists_max {Γ : Type*} [AddCommMonoid ι] [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] (𝒜 : ι → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (κ : ι → Γ)
    (hκ : Function.Injective κ) (hadd : ∀ d e, κ (d + e) = κ d + κ e) (x y : ⨁ i, 𝒜 i) (P : Ideal S)
    [hP : P.IsPrime] (hx : ∃ d, (x d : S) ∉ P) (hy : ∃ e, (y e : S) ∉ P) :
    ∃ dm em, (x dm : S) ∉ P ∧ (y em : S) ∉ P ∧ (∀ d, (x d : S) ∉ P → κ d ≤ κ dm) ∧
      (∀ e, (y e : S) ∉ P → κ e ≤ κ em) ∧ (((x * y) (dm + em) : 𝒜 (dm + em)) : S) ∉ P := by
  classical
  have hsx : ∀ d, (x d : S) ∉ P → d ∈ x.support := fun d hd =>
    DFinsupp.mem_support_iff.2 fun h0 => hd (by simp [h0])
  have hsy : ∀ e, (y e : S) ∉ P → e ∈ y.support := fun e he =>
    DFinsupp.mem_support_iff.2 fun h0 => he (by simp [h0])
  obtain ⟨d0, hd0⟩ := hx
  obtain ⟨e0, he0⟩ := hy
  obtain ⟨dm, hdmD, hdm⟩ := Finset.exists_max_image (x.support.filter fun d => (x d : S) ∉ P) κ
    ⟨d0, Finset.mem_filter.2 ⟨hsx d0 hd0, hd0⟩⟩
  obtain ⟨em, hemE, hem⟩ := Finset.exists_max_image (y.support.filter fun e => (y e : S) ∉ P) κ
    ⟨e0, Finset.mem_filter.2 ⟨hsy e0 he0, he0⟩⟩
  have hD : ∀ d, (x d : S) ∉ P → κ d ≤ κ dm := fun d hd => hdm d (Finset.mem_filter.2 ⟨hsx d hd, hd⟩)
  have hE : ∀ e, (y e : S) ∉ P → κ e ≤ κ em := fun e he => hem e (Finset.mem_filter.2 ⟨hsy e he, he⟩)
  have hxm : (x dm : S) ∉ P := (Finset.mem_filter.1 hdmD).2
  have hym : (y em : S) ∉ P := (Finset.mem_filter.1 hemE).2
  refine ⟨dm, em, hxm, hym, hD, hE, fun hmem => ?_⟩
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.mul_apply_sub_mem 𝒜 x y P dm em (fun d e hde hne => by
    by_contra hc
    have hxd : (x d : S) ∉ P := fun h => hc (P.mul_mem_right _ h)
    have hye : (y e : S) ∉ P := fun h => hc (P.mul_mem_left _ h)
    have h1 := hD d hxd
    have h2 := hE e hye
    have hsum : κ d + κ e = κ dm + κ em := by rw [← hadd, ← hadd, hde]
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd hsum (ne_of_lt (add_lt_add_of_lt_of_le h1 h2))
    · rw [h1] at hsum
      exact hne (Prod.ext (hκ h1) (hκ (add_left_cancel hsum))))
  have hprod : (x dm : S) * (y em : S) ∈ P := by
    have := P.sub_mem hmem hsub
    simpa using this
  rcases hP.mem_or_mem hprod with h | h
  exacts [hxm h, hym h]

end

section

variable {S : Type*} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.exists_degrees_not_mem_of_mul_eq_one {l : ℕ} (𝒜 : (Fin l → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜]
    (x y : ⨁ i, 𝒜 i) (hxy : x * y = 1) (P : Ideal S) [P.IsPrime]
    (hx : ∃ d, (x d : S) ∉ P) (hy : ∃ e, (y e : S) ∉ P) :
    ∃ dm : Fin l → ℤ, (∀ d, (x d : S) ∉ P → d = dm) ∧ (∀ e, (y e : S) ∉ P → e = -dm) := by
  have hone : ∀ n, (((1 : ⨁ i, 𝒜 i) n : 𝒜 n) : S) ∉ P → n = 0 := by
    intro n hn
    by_contra h0
    apply hn
    rw [DirectSum.one_def, DirectSum.of_eq_of_ne 0 n _ h0]
    simp
  obtain ⟨dM, eM, hxM, hyM, hD, hE, hM⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.exists_max 𝒜 (fun d => toLex d) toLex.injective (fun _ _ => rfl) x y P hx hy
  obtain ⟨dm, em, hxm, hym, hD', hE', hm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.exists_max 𝒜 (fun d => toLex (-d)) (toLex.injective.comp neg_injective)
      (fun d e => by simp only [neg_add]; rfl) x y P hx hy
  rw [hxy] at hM hm
  have h1 := hone _ hM
  have h2 := hone _ hm
  have lo : ∀ d, (x d : S) ∉ P → toLex dm ≤ toLex d := fun d hd => by
    have := hD' d hd
    exact neg_le_neg_iff.1 this
  have lo' : ∀ e, (y e : S) ∉ P → toLex em ≤ toLex e := fun e he => by
    have := hE' e he
    exact neg_le_neg_iff.1 this
  have hsum : toLex dm + toLex em = toLex dM + toLex eM := by
    change toLex (dm + em) = toLex (dM + eM)
    rw [h1, h2]
  have hdd : toLex dm = toLex dM := by
    rcases (lo dM hxM).lt_or_eq with h | h
    · exact absurd hsum (ne_of_lt (add_lt_add_of_lt_of_le h (lo' eM hyM)))
    · exact h
  have hee : toLex em = toLex eM := by
    rw [hdd] at hsum
    exact add_left_cancel hsum
  refine ⟨dM, fun d hd => toLex.injective (le_antisymm (hD d hd) (hdd ▸ lo d hd)), fun e he => ?_⟩
  have : e = eM := toLex.injective (le_antisymm (hE e he) (hee ▸ lo' e he))
  rw [this]
  exact eq_neg_of_add_eq_zero_right h1

end

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.existsDegreeZeroUnitFactor : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsDegreeZeroUnitFactor.{u} := by
  intro l S _ 𝒜 _ a b v ha hb hv hab
  classical
  obtain ⟨U, rfl⟩ := hv
  have hxy : decompose 𝒜 (U : S) * decompose 𝒜 ((U⁻¹ : Sˣ) : S) = 1 := by
    rw [← decompose_mul, U.mul_inv, decompose_one]
  set x := decompose 𝒜 (U : S) with hxdef
  set y := decompose 𝒜 ((U⁻¹ : Sˣ) : S) with hydef
  set v0 : S := (x 0 : S) with hv0def
  set w0 : S := (y 0 : S) with hw0def
  have h0 : ∀ s t : S, t ∈ 𝒜 0 → s * t ∈ 𝒜 0 → s * t = (decompose 𝒜 s 0 : S) * t := by
    intro s t ht hst
    have := coe_decompose_mul_add_of_right_mem (𝒜 := 𝒜) (a := s) (i := 0) ht
    rw [zero_add] at this
    rw [← this, decompose_of_mem_same 𝒜 hst]
  have ha0 : a = v0 * b := by
    have := h0 _ _ hb (hab ▸ ha)
    rw [← hab] at this
    exact this
  have hba : b = ((U⁻¹ : Sˣ) : S) * a := by rw [hab, ← mul_assoc, U.inv_mul, one_mul]
  have hb0 : b = w0 * a := by
    have := h0 _ _ ha (hba ▸ hb)
    rw [← hba] at this
    exact this
  have hv0 : v0 ∈ 𝒜 0 := (x 0).2
  have hw0 : w0 ∈ 𝒜 0 := (y 0).2
  have hone0 : (1 : S) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hmul0 : ∀ s t : S, s ∈ 𝒜 0 → t ∈ 𝒜 0 → s * t ∈ 𝒜 0 := fun s t hs ht => by
    simpa using SetLike.mul_mem_graded hs ht
  have hprime : ∀ P : Ideal S, P.IsPrime → (1 - v0 * w0) * (v0 + w0 - v0 * w0) ∈ P := by
    intro P hP
    have hnot : ∀ r : S, IsUnit r → ¬ ∀ d, (decompose 𝒜 r d : S) ∈ P := by
      intro r hr hall
      apply hP.ne_top (Ideal.eq_top_of_isUnit_mem P _ hr)
      rw [← sum_support_decompose 𝒜 r]
      exact Ideal.sum_mem _ fun d _ => hall d
    have hx : ∃ d, (x d : S) ∉ P := by
      by_contra hc
      push Not at hc
      exact hnot _ U.isUnit hc
    have hy : ∃ e, (y e : S) ∉ P := by
      by_contra hc
      push Not at hc
      exact hnot _ U⁻¹.isUnit hc
    obtain ⟨dm, hD, hE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.exists_degrees_not_mem_of_mul_eq_one 𝒜 x y hxy P hx hy
    by_cases hc : v0 ∉ P ∨ w0 ∉ P
    · have hdm0 : dm = 0 := by
        rcases hc with hc | hc
        · exact (hD 0 hc).symm
        · have := hE 0 hc
          exact neg_eq_zero.1 this.symm
      have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.mul_apply_sub_mem 𝒜 x y P 0 0 (fun d e hde hne => by
        by_cases hxd : (x d : S) ∈ P
        · exact P.mul_mem_right _ hxd
        · exfalso
          have hd : d = 0 := (hD d hxd).trans hdm0
          subst hd
          rw [zero_add, zero_add] at hde
          exact hne (by rw [hde]))
      rw [hxy, zero_add] at hsub
      have h1 : (((1 : ⨁ i, 𝒜 i) 0 : 𝒜 0) : S) = 1 := by
        rw [DirectSum.one_def, DirectSum.of_eq_same]
        rfl
      rw [h1] at hsub
      exact P.mul_mem_right _ hsub
    · push Not at hc
      obtain ⟨h1, h2⟩ := hc
      exact P.mul_mem_left _ (P.sub_mem (P.add_mem h1 h2) (P.mul_mem_right _ h1))
  have hnil : IsNilpotent ((1 - v0 * w0) * (v0 + w0 - v0 * w0)) :=
    (nilpotent_iff_mem_prime).2 hprime
  refine ⟨v0 + (1 - v0 * w0), add_mem hv0 (sub_mem hone0 (hmul0 _ _ hv0 hw0)), ?_, ?_⟩
  · have hu : IsUnit ((v0 + (1 - v0 * w0)) * (w0 + (1 - v0 * w0))) := by
      have := hnil.isUnit_one_add
      convert this using 1
      ring
    exact isUnit_of_mul_isUnit_left hu
  · linear_combination ha0 - hb0 - w0 * ha0

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.GradedUnits
