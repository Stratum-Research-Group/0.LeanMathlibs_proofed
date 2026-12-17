import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ApproxConstant
open scoped BigOperators
open MvPowerSeries IsLocalRing
open Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection

section
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData k A σ)

theorem eq_add_smul_single_of_eraseCoordinate_eq {i₀ : σ} {p p₁ : σ → ℤ} (h : eraseCoordinate i₀ p = eraseCoordinate i₀ p₁) (hle : p₁ i₀ ≤ p i₀) :
    p = p₁ + (p i₀ - p₁ i₀).toNat • (Pi.single i₀ 1 : σ → ℤ) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (by omega)]; ring
  · have := congrFun h i
    simp only [eraseCoordinate, Function.update_of_ne hi] at this
    simp [Pi.single_eq_of_ne hi, this]

variable [IsNoetherianRing A]

theorem sup_maximalIdeal_pow_le_monomialSpanSupMaxPow (hA : S.ExistsApproxConstantLift) (i₀ : σ) (hV : S.Valid (Pi.single i₀ 1)) (I : Ideal A)
    (hI : ∀ N : σ →₀ ℕ, N i₀ = 0 → ∀ f ∈ I, S.D N f ∈ I) (n : ℕ) :
    I ⊔ maximalIdeal A ^ n ≤ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ n := by
  classical
  set Fl := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).toFinset with hFl
  have hval : ∀ p ∈ Fl, S.Valid p := fun p hp => ((S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.1 hp).1
  have hsep := fun p0 (h : p0 ∈ Fl) => exists_sum_coeffProdOneAddXZPow_eq_ite_eraseCoordinate S i₀ Fl hval p0 h
  choose T c hT hc using hsep
  set Dm := Fl.attach.sup (fun q => (T q.1 q.2).sup Finsupp.degree) with hDm
  have hD : ∀ p0 (h : p0 ∈ Fl), ∀ N ∈ T p0 h, N.degree ≤ Dm := by
    intro p0 h N hN
    have h1 : N.degree ≤ (T p0 h).sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) hN
    have h2 := Finset.le_sup (f := fun q : Fl => (T q.1 q.2).sup Finsupp.degree) (Finset.mem_attach Fl ⟨p0, h⟩)
    exact h1.trans h2
  obtain ⟨Dn, hsmall⟩ := exists_mem_maximalIdeal_pow_of_isApproxConstant S hA n
  set n0 := n + (Dm + Dn) with hn0
  have hJ : ∀ N : σ →₀ ℕ, N i₀ = 0 → ∀ f ∈ I ⊔ maximalIdeal A ^ n, S.logHasseDeriv N f ∈ I ⊔ maximalIdeal A ^ n := by
    intro N hN f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData.logHasseDeriv, map_add, mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (hI N hN a ha)) (S.logHasseDeriv_mem_maximalIdeal_pow N hb)
  have hw0 : (Pi.single i₀ 1 : σ → ℤ) ≠ 0 := by
    intro h; have := congrFun h i₀; simp at this
  set w := S.mon (Pi.single i₀ 1) with hw
  have hwm : w ∈ maximalIdeal A := S.monomial_mem_maximalIdeal hV hw0
  intro g hg
  obtain ⟨F, l, hF, he⟩ := S.hasApproxMonomialExpansion_of_mem_pow hA n0 0 n g (by simp)
  rw [zero_add] at he
  set F' := F.filter (fun p => S.mon p ∉ maximalIdeal A ^ n ∧ l p ∉ maximalIdeal A) with hF'
  have he' : g - ∑ p ∈ F', l p * S.mon p ∈ maximalIdeal A ^ n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => S.mon p ∉ maximalIdeal A ^ n ∧ l p ∉ maximalIdeal A)
      (fun p => l p * S.mon p)
    have hrest : ∑ p ∈ F.filter (fun p => ¬ (S.mon p ∉ maximalIdeal A ^ n ∧ l p ∉ maximalIdeal A)), l p * S.mon p ∈
        maximalIdeal A ^ n := by
      refine Ideal.sum_mem _ fun p hp => ?_
      obtain ⟨hpF, hnot⟩ := Finset.mem_filter.1 hp
      by_cases h1 : S.mon p ∈ maximalIdeal A ^ n
      · exact Ideal.mul_mem_left _ _ h1
      · have h2 : l p ∈ maximalIdeal A := by
          by_contra h2; exact hnot ⟨h1, h2⟩
        exact Ideal.mul_mem_right _ _ (hsmall _ h2 (isApproxConstant_of_le S (by omega) (hF p hpF).2.2))
    have := Ideal.add_mem _ he hrest
    rw [← hsplit] at this
    convert this using 1
    ring
  have hF'l : ∀ p ∈ F', p ∈ Fl := by
    intro p hp
    obtain ⟨hpF, hpn, -⟩ := Finset.mem_filter.1 hp
    exact (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.2 ⟨(hF p hpF).1, hpn⟩
  have hterm : ∀ p0 ∈ F', l p0 * S.mon p0 ∈ S.monomialSpanSupMaxPow I n := by
    intro p0 hp0
    have hpl := hF'l p0 hp0
    set Cl := F'.filter (fun p => eraseCoordinate i₀ p = eraseCoordinate i₀ p0) with hCl
    have hG : ∑ p ∈ Cl, l p * S.mon p ∈ I ⊔ maximalIdeal A ^ n := by
      have h1 := projectionCombination_mem S (T p0 hpl) (c p0 hpl) _ (fun N hN => hJ N (hT p0 hpl N hN).1) hg
      have h2 := projectionCombination_sum_sub_mem_maximalIdeal_pow S (T p0 hpl) (c p0 hpl) (fun N hN => (hT p0 hpl N hN).2) Dm (hD p0 hpl) n0 F' l
        (fun q hq => ⟨(hF q (Finset.mem_filter.1 hq).1).1, (hF q (Finset.mem_filter.1 hq).1).2.2⟩)
      have hsum : ∑ q ∈ F', algebraMap k A (∑ N ∈ T p0 hpl, c p0 hpl N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow q N) * (l q * S.mon q) = ∑ p ∈ Cl, l p * S.mon p := by
        rw [Finset.sum_congr rfl fun q hq => by rw [hc p0 hpl q (hF'l q hq)]]
        simp only [apply_ite (algebraMap k A), map_one, map_zero, ite_mul, one_mul, zero_mul]
        exact (Finset.sum_filter (s := F') _ _).symm
      rw [hsum] at h2
      have h2' : projectionCombination S (T p0 hpl) (c p0 hpl) (∑ p ∈ F', l p * S.mon p) - ∑ p ∈ Cl, l p * S.mon p ∈ maximalIdeal A ^ n :=
        Ideal.pow_le_pow_right (by omega) h2
      have h3 := projectionCombination_mem S (T p0 hpl) (c p0 hpl) (maximalIdeal A ^ n) (fun N _ f hf => S.logHasseDeriv_mem_maximalIdeal_pow N hf) he'
      rw [projectionCombination_sub] at h3
      have e : ∑ p ∈ Cl, l p * S.mon p = projectionCombination S (T p0 hpl) (c p0 hpl) g -
          (projectionCombination S (T p0 hpl) (c p0 hpl) g - projectionCombination S (T p0 hpl) (c p0 hpl) (∑ q ∈ F', l q * S.mon q)) -
          (projectionCombination S (T p0 hpl) (c p0 hpl) (∑ q ∈ F', l q * S.mon q) - ∑ p ∈ Cl, l p * S.mon p) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 (Submodule.mem_sup_right h3)) (Submodule.mem_sup_right h2')
    have hp0Cl : p0 ∈ Cl := Finset.mem_filter.2 ⟨hp0, rfl⟩
    obtain ⟨p₁, hp₁, hmin⟩ := Finset.exists_min_image Cl (fun p => p i₀) ⟨p0, hp0Cl⟩
    have hp₁F' := (Finset.mem_filter.1 hp₁).1
    have hp₁v : S.Valid p₁ := hval _ (hF'l _ hp₁F')
    set kk' : (σ → ℤ) → ℕ := fun p => (p i₀ - p₁ i₀).toNat with hkk
    have hdec : ∀ p ∈ Cl, p = p₁ + kk' p • (Pi.single i₀ 1 : σ → ℤ) := fun p hp =>
      eq_add_smul_single_of_eraseCoordinate_eq ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm) (hmin p hp)
    have hmon : ∀ p ∈ Cl, S.mon p = S.mon p₁ * w ^ kk' p := by
      intro p hp
      have h1 := S.isAdmissible_nsmul_and_monomial_nsmul hV (kk' p)
      conv_lhs => rw [hdec p hp]
      rw [S.mon_add _ _ hp₁v h1.1, h1.2]
    set u := ∑ p ∈ Cl, l p * w ^ kk' p with hu
    have hGu : ∑ p ∈ Cl, l p * S.mon p = S.mon p₁ * u := by
      rw [hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [hmon p hp]; ring
    have huu : IsUnit u := by
      by_contra hnu
      have hum : u ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 hnu
      have hrest : ∑ p ∈ Cl.erase p₁, l p * w ^ kk' p ∈ maximalIdeal A := by
        refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
        obtain ⟨hne, hpCl⟩ := Finset.mem_erase.1 hp
        have hk : kk' p ≠ 0 := by
          intro hk
          apply hne
          have := hdec p hpCl
          rw [hk, zero_smul, add_zero] at this
          exact this
        exact Ideal.pow_mem_of_mem _ hwm _ (Nat.pos_of_ne_zero hk)
      have hsplit := Finset.add_sum_erase Cl (fun p => l p * w ^ kk' p) hp₁
      have hk1 : kk' p₁ = 0 := by simp [hkk]
      simp only [hk1, pow_zero, mul_one] at hsplit
      have : l p₁ ∈ maximalIdeal A := by
        have h5 := Ideal.sub_mem _ hum hrest
        rw [hu, ← hsplit, add_sub_cancel_right] at h5
        exact h5
      exact (Finset.mem_filter.1 hp₁F').2.2 this
    have hp₁I : S.mon p₁ ∈ I ⊔ maximalIdeal A ^ n := by
      obtain ⟨u', hu'⟩ := huu
      have : S.mon p₁ = ((u'⁻¹ : Aˣ) : A) * (S.mon p₁ * u) := by
        rw [← hu', mul_comm (S.mon p₁), ← mul_assoc, Units.inv_mul, one_mul]
      rw [this, ← hGu]
      exact Ideal.mul_mem_left _ _ hG
    rw [hmon p0 hp0Cl, ← mul_assoc, mul_comm (l p0), mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p₁, hp₁v, hp₁I, rfl⟩)
  have := Ideal.add_mem _ (Submodule.mem_sup_right he' : _ ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ n)
    (Submodule.mem_sup_left (Ideal.sum_mem _ hterm))
  rwa [sub_add_cancel] at this

theorem ideal_eq_span_monomial_of_hasseDeriv_mem (hA : S.ExistsApproxConstantLift) (i₀ : σ) (hV : S.Valid (Pi.single i₀ 1)) (hyl : ∀ p, S.ylead p i₀ = 0) (I : Ideal A)
    (hI : ∀ N : σ →₀ ℕ, N i₀ = 0 → ∀ f ∈ I, S.D N f ∈ I) :
    I = Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p i = 0) ∧ S.mon p ∈ I ∧ x = S.mon p} := by
  classical
  set M : Ideal A := Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ I ∧ x = S.mon p} with hM
  have hIM : ∀ t, I ≤ M ⊔ maximalIdeal A ^ t := by
    intro t
    have hex : ∀ p, ∃ n, S.mon p ∈ I ∨ S.mon p ∉ I ⊔ maximalIdeal A ^ n := by
      intro p
      by_cases h : S.mon p ∈ I
      · exact ⟨0, Or.inl h⟩
      · by_contra hne
        push Not at hne
        exact h (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow I fun n => (hne n).2)
    choose np hnp using hex
    set Ft := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow t).toFinset with hFt
    set n1 := t + ∑ p ∈ Ft, np p with hn1
    intro x hx
    have h1 := sup_maximalIdeal_pow_le_monomialSpanSupMaxPow S hA i₀ hV I hI n1 (Submodule.mem_sup_left hx)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    refine Ideal.add_mem _ ?_ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) hb))
    have hle : S.monomialSpanSupMaxPow I n1 ≤ M ⊔ maximalIdeal A ^ t := by
      rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData.monomialSpanSupMaxPow, Ideal.span_le]
      rintro y ⟨p, hp, hpI, rfl⟩
      by_cases hpt : S.mon p ∈ maximalIdeal A ^ t
      · exact Submodule.mem_sup_right hpt
      · have hpF : p ∈ Ft := by rw [hFt, Set.Finite.mem_toFinset]; exact ⟨hp, hpt⟩
        rcases hnp p with h | h
        · exact Submodule.mem_sup_left (Ideal.subset_span ⟨p, hp, h, rfl⟩)
        · exfalso
          apply h
          have : np p ≤ n1 := by
            have := Finset.single_le_sum (f := np) (fun _ _ => Nat.zero_le _) hpF
            omega
          exact (sup_le_sup_left (Ideal.pow_le_pow_right this) I) hpI
    exact hle ha
  have hIM' : I ≤ M := fun x hx => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow M fun t => hIM t hx
  apply le_antisymm
  · refine hIM'.trans ?_
    rw [hM, Ideal.span_le]
    rintro y ⟨p, hp, hpI, rfl⟩
    obtain ⟨hq, hqy, hD, hsum⟩ := S.ylead_spec p hp
    have hqI : S.mon (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent S.isY (S.ylead p)) ∈ I := by rw [← hD]; exact hI _ (hyl p) _ hpI
    have e := congrArg S.mon hsum
    rw [S.mon_add _ _ (S.isAdmissible_yExponent_and_monomial_mem_pow _).1 hq] at e
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hq, hqy, hqI, rfl⟩)
  · rw [Ideal.span_le]
    rintro y ⟨p, _, _, hp, rfl⟩
    exact hp

end
end Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection
