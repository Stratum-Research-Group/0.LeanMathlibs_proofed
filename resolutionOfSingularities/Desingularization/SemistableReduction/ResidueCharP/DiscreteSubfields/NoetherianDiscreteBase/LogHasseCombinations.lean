import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansion
open scoped BigOperators
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion

section
variable {A : Type u} [CommRing A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : MonomialHasseSystem A σ)

theorem logHasse_sub (N : σ →₀ ℕ) (a b : A) : S.logHasse N (a - b) = S.logHasse N a - S.logHasse N b := by
  simp only [MonomialHasseSystem.logHasse, map_sub, mul_sub]

theorem logHasse_sum {ι : Type} (N : σ →₀ ℕ) (s : Finset ι) (f : ι → A) : S.logHasse N (∑ i ∈ s, f i) = ∑ i ∈ s, S.logHasse N (f i) := by
  simp only [MonomialHasseSystem.logHasse, map_sum, Finset.mul_sum]

theorem exists_combination_eq_indicator_snd_eq (Fl : Finset (ℤ × (σ → ℤ))) (hFl : ∀ p ∈ Fl, S.Valid p) (p0 : ℤ × (σ → ℤ)) (hp0 : p0 ∈ Fl) :
    ∃ (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → A), (∀ N ∈ T, ∀ i, S.isW i = true → N i = 0) ∧
      ∀ p ∈ Fl, ∑ N ∈ T, c N * coeffProdOneAddXZpow p.2 N = if p.2 = p0.2 then 1 else 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_sum_coeff_prodOneAddXZpow_eq_ite_of_isLocalRing (A := A) (Fl.image Prod.snd) p0.2 (Finset.mem_image_of_mem _ hp0)
  refine ⟨c₀.support.filter (fun N => ∀ i, S.isW i = true → N i = 0), c₀, fun N hN => (Finset.mem_filter.1 hN).2,
    fun p hp => ?_⟩
  rw [← hc₀ p.2 (Finset.mem_image_of_mem _ hp), Finsupp.sum]
  refine Finset.sum_filter_of_ne fun N _ hne => ?_
  by_contra hadm
  apply hne
  push Not at hadm
  have h0 : (coeffProdOneAddXZpow p.2 N : A) = 0 := S.coeff_eq_zero_of_exists_isW p N (hFl p hp) hadm
  rw [h0, mul_zero]

noncomputable def logHasseCombination (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → A) (g : A) : A := ∑ N ∈ T, c N * S.logHasse N g

theorem logHasseCombination_sub (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → A) (a b : A) :
    logHasseCombination S T c (a - b) = logHasseCombination S T c a - logHasseCombination S T c b := by
  simp only [logHasseCombination, logHasse_sub, mul_sub, Finset.sum_sub_distrib]

theorem logHasseCombination_mem (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → A) (J : Ideal A) (hJ : ∀ N ∈ T, ∀ f ∈ J, S.logHasse N f ∈ J) {g : A}
    (hg : g ∈ J) : logHasseCombination S T c g ∈ J :=
  Ideal.sum_mem _ fun N hN => Ideal.mul_mem_left _ _ (hJ N hN g hg)

theorem logHasseCombination_sum_sub_sum_mem_pow (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → A) (hT : ∀ N ∈ T, ∀ i, S.isW i = true → N i = 0) (Dm : ℕ)
    (hD : ∀ N ∈ T, N.degree ≤ Dm) (n0 : ℕ) (F : Finset (ℤ × (σ → ℤ))) (l : ℤ × (σ → ℤ) → A)
    (hl : ∀ p ∈ F, S.Valid p ∧ S.IsApproxConstant n0 (l p)) :
    logHasseCombination S T c (∑ p ∈ F, l p * S.mon p) - ∑ p ∈ F, (∑ N ∈ T, c N * coeffProdOneAddXZpow p.2 N) * (l p * S.mon p) ∈
      maximalIdeal A ^ (n0 - Dm) := by
  classical
  have hLogHasseSum : ∑ N ∈ T, ∑ p ∈ F, c N * (l p * S.logHasse N (S.mon p)) =
      ∑ p ∈ F, (∑ N ∈ T, c N * coeffProdOneAddXZpow p.2 N) * (l p * S.mon p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [S.logHasse_monomial_eq_coeffProdOneAddXZpow_mul (hl p hp).1]; ring
  have hdiff : logHasseCombination S T c (∑ p ∈ F, l p * S.mon p) - ∑ p ∈ F, (∑ N ∈ T, c N * coeffProdOneAddXZpow p.2 N) * (l p * S.mon p) =
      ∑ N ∈ T, ∑ p ∈ F, c N * (S.logHasse N (l p * S.mon p) - l p * S.logHasse N (S.mon p)) := by
    rw [← hLogHasseSum]
    simp only [logHasseCombination, logHasse_sum, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine Ideal.sum_mem _ fun N hN => Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (by have := hD N hN; omega) (S.logHasse_mul_sub_mul_logHasse_mem_of_isApproxConstant (hl p hp).2 N (hT N hN) (S.mon p))

theorem eq_add_toNat_smul_of_snd_eq {p p₁ : ℤ × (σ → ℤ)} (h : p.2 = p₁.2) (hle : p₁.1 ≤ p.1) :
    p = p₁ + (p.1 - p₁.1).toNat • ((1, 0) : ℤ × (σ → ℤ)) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (by omega)]; ring
  · rw [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, h]

theorem sup_pow_le_monomialIdealModPow_sup_pow (hE : UnitMonomialExpansionExists.{u}) (hA : S.HasApproxConstantLifts) (I : Ideal A) (hI : ∀ N : σ →₀ ℕ, ∀ f ∈ I, S.D N f ∈ I) (n : ℕ) :
    I ⊔ maximalIdeal A ^ n ≤ S.monomialIdealModPow I n ⊔ maximalIdeal A ^ n := by
  classical
  set Fl := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).toFinset with hFl
  have hval : ∀ p ∈ Fl, S.Valid p := fun p hp => ((S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.1 hp).1
  have hsep := fun p0 (h : p0 ∈ Fl) => exists_combination_eq_indicator_snd_eq S Fl hval p0 h
  choose T c hT hc using hsep
  set Dm := Fl.attach.sup (fun q => (T q.1 q.2).sup Finsupp.degree) with hDm
  have hD : ∀ p0 (h : p0 ∈ Fl), ∀ N ∈ T p0 h, N.degree ≤ Dm := by
    intro p0 h N hN
    have h1 : N.degree ≤ (T p0 h).sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) hN
    have h2 := Finset.le_sup (f := fun q : Fl => (T q.1 q.2).sup Finsupp.degree) (Finset.mem_attach Fl ⟨p0, h⟩)
    exact h1.trans h2
  set n0 := n + Dm with hn0
  have hJ : ∀ N : σ →₀ ℕ, ∀ f ∈ I ⊔ maximalIdeal A ^ n, S.logHasse N f ∈ I ⊔ maximalIdeal A ^ n := by
    intro N f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [MonomialHasseSystem.logHasse, map_add, mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (hI N a ha)) (S.logHasse_mem_maximalIdeal_pow N hb)
  have hV : S.Valid (1, 0) := S.valid_w
  have hw0 : ((1, 0) : ℤ × (σ → ℤ)) ≠ 0 := by
    intro h; have := congrArg Prod.fst h; simp at this
  set w := S.mon (1, 0) with hw
  have hwm : w ∈ maximalIdeal A := S.monomial_mem_maximalIdeal hV hw0
  intro g hg
  obtain ⟨F, l, hF, he⟩ := hE A σ S hA n0 0 n g (by simp)
  rw [zero_add] at hF he
  have hFl' : ∀ p ∈ F, p ∈ Fl := fun p hp => (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.2 ⟨(hF p hp).1, (hF p hp).2.2.1⟩
  have hterm : ∀ p0 ∈ F, l p0 * S.mon p0 ∈ S.monomialIdealModPow I n := by
    intro p0 hp0
    have hpl := hFl' p0 hp0
    set Cl := F.filter (fun p => p.2 = p0.2) with hCl
    have hG : ∑ p ∈ Cl, l p * S.mon p ∈ I ⊔ maximalIdeal A ^ n := by
      have h1 := logHasseCombination_mem S (T p0 hpl) (c p0 hpl) _ (fun N _ => hJ N) hg
      have h2 := logHasseCombination_sum_sub_sum_mem_pow S (T p0 hpl) (c p0 hpl) (hT p0 hpl) Dm (hD p0 hpl) n0 F l
        (fun q hq => ⟨(hF q hq).1, (hF q hq).2.2.2.1⟩)
      have hsum : ∑ q ∈ F, (∑ N ∈ T p0 hpl, c p0 hpl N * coeffProdOneAddXZpow q.2 N) * (l q * S.mon q) = ∑ p ∈ Cl, l p * S.mon p := by
        rw [Finset.sum_congr rfl fun q hq => by rw [hc p0 hpl q (hFl' q hq)]]
        simp only [ite_mul, one_mul, zero_mul]
        exact (Finset.sum_filter (s := F) _ _).symm
      rw [hsum] at h2
      have h2' : logHasseCombination S (T p0 hpl) (c p0 hpl) (∑ p ∈ F, l p * S.mon p) - ∑ p ∈ Cl, l p * S.mon p ∈ maximalIdeal A ^ n :=
        Ideal.pow_le_pow_right (by omega) h2
      have h3 := logHasseCombination_mem S (T p0 hpl) (c p0 hpl) (maximalIdeal A ^ n) (fun N _ f hf => S.logHasse_mem_maximalIdeal_pow N hf) he
      rw [logHasseCombination_sub] at h3
      have e : ∑ p ∈ Cl, l p * S.mon p = logHasseCombination S (T p0 hpl) (c p0 hpl) g -
          (logHasseCombination S (T p0 hpl) (c p0 hpl) g - logHasseCombination S (T p0 hpl) (c p0 hpl) (∑ q ∈ F, l q * S.mon q)) -
          (logHasseCombination S (T p0 hpl) (c p0 hpl) (∑ q ∈ F, l q * S.mon q) - ∑ p ∈ Cl, l p * S.mon p) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 (Submodule.mem_sup_right h3)) (Submodule.mem_sup_right h2')
    have hp0Cl : p0 ∈ Cl := Finset.mem_filter.2 ⟨hp0, rfl⟩
    obtain ⟨p₁, hp₁, hmin⟩ := Finset.exists_min_image Cl (fun p => p.1) ⟨p0, hp0Cl⟩
    have hp₁F := (Finset.mem_filter.1 hp₁).1
    have hp₁v : S.Valid p₁ := (hF _ hp₁F).1
    set kk' : ℤ × (σ → ℤ) → ℕ := fun p => (p.1 - p₁.1).toNat with hkk
    have hdec : ∀ p ∈ Cl, p = p₁ + kk' p • ((1, 0) : ℤ × (σ → ℤ)) := fun p hp =>
      eq_add_toNat_smul_of_snd_eq ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm) (hmin p hp)
    have hmon : ∀ p ∈ Cl, S.mon p = S.mon p₁ * w ^ kk' p := by
      intro p hp
      have h1 := S.isExponent_nsmul_and_monomial_nsmul_eq_pow hV (kk' p)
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
      exact (IsLocalRing.mem_maximalIdeal _).1 this (hF _ hp₁F).2.2.2.2
    have hp₁I : S.mon p₁ ∈ I ⊔ maximalIdeal A ^ n := by
      obtain ⟨u', hu'⟩ := huu
      have : S.mon p₁ = ((u'⁻¹ : Aˣ) : A) * (S.mon p₁ * u) := by
        rw [← hu', mul_comm (S.mon p₁), ← mul_assoc, Units.inv_mul, one_mul]
      rw [this, ← hGu]
      exact Ideal.mul_mem_left _ _ hG
    rw [hmon p0 hp0Cl, ← mul_assoc, mul_comm (l p0), mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p₁, hp₁v, hp₁I, rfl⟩)
  have := Ideal.add_mem _ (Submodule.mem_sup_right he : _ ∈ S.monomialIdealModPow I n ⊔ maximalIdeal A ^ n)
    (Submodule.mem_sup_left (Ideal.sum_mem _ hterm))
  rwa [sub_add_cancel] at this

variable [IsNoetherianRing A]

theorem eq_span_monomial_of_hasse_mem (hE : UnitMonomialExpansionExists.{u}) (hA : S.HasApproxConstantLifts) (I : Ideal A) (hI : ∀ N : σ →₀ ℕ, ∀ f ∈ I, S.D N f ∈ I) :
    I = Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p.2 i = 0) ∧ S.mon p ∈ I ∧ x = S.mon p} := by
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
        exact h (MonomialHasseSystem.mem_of_forall_mem_sup_maximalIdeal_pow I fun n => (hne n).2)
    choose np hnp using hex
    set Ft := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow t).toFinset with hFt
    set n1 := t + ∑ p ∈ Ft, np p with hn1
    intro x hx
    have h1 := sup_pow_le_monomialIdealModPow_sup_pow S hE hA I hI n1 (Submodule.mem_sup_left hx)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    refine Ideal.add_mem _ ?_ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) hb))
    have hle : S.monomialIdealModPow I n1 ≤ M ⊔ maximalIdeal A ^ t := by
      rw [MonomialHasseSystem.monomialIdealModPow, Ideal.span_le]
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
  have hIM' : I ≤ M := fun x hx => MonomialHasseSystem.mem_of_forall_mem_sup_maximalIdeal_pow M fun t => hIM t hx
  apply le_antisymm
  · refine hIM'.trans ?_
    rw [hM, Ideal.span_le]
    rintro y ⟨p, hp, hpI, rfl⟩
    obtain ⟨hq, hqy, hD, hsum⟩ := S.ylead_spec p hp
    have hqI : S.mon (p - yExponentPair S.isY (S.ylead p)) ∈ I := by rw [← hD]; exact hI _ _ hpI
    have e := congrArg S.mon hsum
    rw [S.mon_add _ _ (S.isExponent_yExponentPair_and_monomial_mem _).1 hq] at e
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hq, hqy, hqI, rfl⟩)
  · rw [Ideal.span_le]
    rintro y ⟨p, _, _, hp, rfl⟩
    exact hp

end

theorem stableIdealSpannedByMonomials_of_unitMonomialExpansionExists (hE : UnitMonomialExpansionExists.{u}) : StableIdealSpannedByMonomials.{u} :=
  fun _ _ _ _ _ _ _ S hA I hI => eq_span_monomial_of_hasse_mem S hE hA I hI

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
