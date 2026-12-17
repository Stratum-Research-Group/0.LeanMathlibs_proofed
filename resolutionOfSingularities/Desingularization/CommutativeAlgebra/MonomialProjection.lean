import Desingularization.CommutativeAlgebra.ApproxMonomialExpansion
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

namespace HasseMonomialData
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : HasseMonomialData k A σ)

noncomputable def projection (c : (σ →₀ ℕ) →₀ k) (g : A) : A := by
  classical
  exact ∑ N ∈ c.support.filter (fun N => ∀ i, S.isW i = true → N i = 0), algebraMap k A (c N) * S.logHasseDeriv N g

theorem logHasseDeriv_sub (N : σ →₀ ℕ) (a b : A) : S.logHasseDeriv N (a - b) = S.logHasseDeriv N a - S.logHasseDeriv N b := by
  simp only [logHasseDeriv, map_sub, mul_sub]

theorem logHasseDeriv_sum (N : σ →₀ ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : S.logHasseDeriv N (∑ i ∈ s, f i) = ∑ i ∈ s, S.logHasseDeriv N (f i) := by
  simp only [logHasseDeriv, map_sum, Finset.mul_sum]

theorem projection_sub (c : (σ →₀ ℕ) →₀ k) (a b : A) : S.projection c (a - b) = S.projection c a - S.projection c b := by
  classical
  simp only [projection, logHasseDeriv_sub, mul_sub, Finset.sum_sub_distrib]

theorem projection_mem (c : (σ →₀ ℕ) →₀ k) (J : Ideal A) (hJ : ∀ N, ∀ f ∈ J, S.logHasseDeriv N f ∈ J) {g : A} (hg : g ∈ J) :
    S.projection c g ∈ J := by
  classical
  exact Ideal.sum_mem _ fun N _ => Ideal.mul_mem_left _ _ (hJ N g hg)

theorem projection_sum_sub_mem_maximalIdeal_pow (Fl : Finset (σ → ℤ)) (p0 : σ → ℤ) (c : (σ →₀ ℕ) →₀ k)
    (hc : ∀ p ∈ Fl, (c.sum fun N a => a * coeffProdOneAddXZPow p N) = if p = p0 then 1 else 0) (Dm : ℕ)
    (hD : ∀ N ∈ c.support, N.degree ≤ Dm) (n0 : ℕ) (F : Finset (σ → ℤ)) (hF : F ⊆ Fl) (hp0 : p0 ∈ F)
    (l : (σ → ℤ) → A) (hl : ∀ p ∈ F, S.Valid p ∧ S.IsApproxConstant n0 (l p)) :
    S.projection c (∑ p ∈ F, l p * S.mon p) - l p0 * S.mon p0 ∈ maximalIdeal A ^ (n0 - Dm) := by
  classical
  set Sf := c.support.filter (fun N => ∀ i, S.isW i = true → N i = 0) with hSf
  have hδ : ∀ p ∈ F, ∑ N ∈ Sf, c N * coeffProdOneAddXZPow p N = if p = p0 then 1 else 0 := by
    intro p hp
    rw [← hc p (hF hp), Finsupp.sum, hSf, Finset.sum_filter_of_ne]
    intro N _ hne
    by_contra hw
    push_neg at hw
    obtain ⟨i, hi, hNi⟩ := hw
    exact hne (by rw [S.coeff_eq_zero_of_exists_isW p N (hl p hp).1 ⟨i, hi, hNi⟩, mul_zero])
  have hSumLogHasseDeriv : ∑ N ∈ Sf, ∑ p ∈ F, algebraMap k A (c N) * (l p * S.logHasseDeriv N (S.mon p)) = l p0 * S.mon p0 := by
    rw [Finset.sum_comm]
    have : ∀ p ∈ F, ∑ N ∈ Sf, algebraMap k A (c N) * (l p * S.logHasseDeriv N (S.mon p)) =
        l p * S.mon p * algebraMap k A (∑ N ∈ Sf, c N * coeffProdOneAddXZPow p N) := by
      intro p hp
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [S.logHasseDeriv_monomial (hl p hp).1, map_mul]; ring
    rw [Finset.sum_congr rfl this]
    rw [Finset.sum_congr rfl fun p hp => by rw [hδ p hp]]
    simp only [apply_ite (algebraMap k A), map_one, map_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' F p0, if_pos hp0]
  have hdiff : S.projection c (∑ p ∈ F, l p * S.mon p) - l p0 * S.mon p0 =
      ∑ N ∈ Sf, ∑ p ∈ F, algebraMap k A (c N) * (S.logHasseDeriv N (l p * S.mon p) - l p * S.logHasseDeriv N (S.mon p)) := by
    rw [← hSumLogHasseDeriv]
    simp only [projection, ← hSf, S.logHasseDeriv_sum, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine Ideal.sum_mem _ fun N hN => Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
  have hN' := Finset.mem_filter.1 hN
  exact Ideal.pow_le_pow_right (by have := hD N hN'.1; omega) (S.logHasseDeriv_mul_sub_mul_mem_of_isApproxConstant (hl p hp).2 N hN'.2 (S.mon p))

def monomialSpanSupMaxPow (I : Ideal A) (n : ℕ) : Ideal A :=
  Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ I ⊔ maximalIdeal A ^ n ∧ x = S.mon p}

theorem monomialSpanSupMaxPow_le (I : Ideal A) (n : ℕ) : S.monomialSpanSupMaxPow I n ≤ I ⊔ maximalIdeal A ^ n := by
  rw [monomialSpanSupMaxPow, Ideal.span_le]
  rintro x ⟨p, _, hp, rfl⟩
  exact hp

variable [IsNoetherianRing A]

theorem sup_maximalIdeal_pow_le_monomialSpanSupMaxPow_sup (hA : S.ExistsApproxConstantLift) (I : Ideal A) (hI : ∀ N, ∀ f ∈ I, S.D N f ∈ I) (n : ℕ) :
    ∀ j ≤ n, I ⊔ maximalIdeal A ^ n ≤ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ j := by
  classical
  set Fl := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).toFinset with hFl
  have hsep : ∀ p0 ∈ Fl, ∃ c : (σ →₀ ℕ) →₀ k, ∀ p ∈ Fl,
      (c.sum fun N a => a * coeffProdOneAddXZPow p N) = if p = p0 then 1 else 0 := fun p0 h => exists_finsupp_sum_coeff_prodOneAddXZPow_eq_ite Fl p0 h
  choose c hc using hsep
  set Dm := Fl.attach.sup (fun q => (c q.1 q.2).support.sup Finsupp.degree) with hDm
  have hD : ∀ p0 (h : p0 ∈ Fl), ∀ N ∈ (c p0 h).support, N.degree ≤ Dm := by
    intro p0 h N hN
    have h1 : N.degree ≤ (c p0 h).support.sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) hN
    have h2 := Finset.le_sup (f := fun q : Fl => (c q.1 q.2).support.sup Finsupp.degree) (Finset.mem_attach Fl ⟨p0, h⟩)
    exact h1.trans h2
  set n0 := n + Dm
  have hJ : ∀ N, ∀ f ∈ I ⊔ maximalIdeal A ^ n, S.logHasseDeriv N f ∈ I ⊔ maximalIdeal A ^ n := by
    intro N f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [logHasseDeriv, map_add, mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (hI N a ha)) (S.logHasseDeriv_mem_maximalIdeal_pow N hb)
  intro j
  induction j with
  | zero => intro _; rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ j ih =>
    intro hj g hg
    obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.1 (ih (by omega) hg)
    have hzJ : z ∈ I ⊔ maximalIdeal A ^ n := by
      have := Ideal.sub_mem _ hg (S.monomialSpanSupMaxPow_le I n hh)
      rwa [add_sub_cancel_left] at this
    obtain ⟨F, l, hF, he⟩ := S.hasApproxMonomialExpansion_of_mem_pow hA n0 j (n - j) z hz
    rw [show j + (n - j) = n by omega] at he
    set F' := F.filter (fun p => S.mon p ∉ maximalIdeal A ^ n) with hF'
    have he' : z - ∑ p ∈ F', l p * S.mon p ∈ maximalIdeal A ^ n := by
      have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => S.mon p ∉ maximalIdeal A ^ n)
        (fun p => l p * S.mon p)
      have hrest : ∑ p ∈ F.filter (fun p => ¬ S.mon p ∉ maximalIdeal A ^ n), l p * S.mon p ∈
          maximalIdeal A ^ n := Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (by
            simpa using (Finset.mem_filter.1 hp).2)
      have := Ideal.add_mem _ he hrest
      rw [← hsplit] at this
      convert this using 1
      ring
    have hF'l : F' ⊆ Fl := by
      intro p hp
      obtain ⟨hpF, hpn⟩ := Finset.mem_filter.1 hp
      rw [hFl, Set.Finite.mem_toFinset]
      exact ⟨(hF p hpF).1, hpn⟩
    have hterm : ∀ p ∈ F', l p * S.mon p ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := by
      intro p hp
      have hpF := (Finset.mem_filter.1 hp).1
      have hpl := hF'l hp
      have h1 := S.projection_mem (c p hpl) _ hJ hzJ
      have h2 := S.projection_sum_sub_mem_maximalIdeal_pow Fl p (c p hpl) (hc p hpl) Dm (hD p hpl) n0 F' hF'l hp l
        (fun q hq => ⟨(hF q (Finset.mem_filter.1 hq).1).1, (hF q (Finset.mem_filter.1 hq).1).2.2⟩)
      rw [show n0 - Dm = n by omega] at h2
      have h3 := S.projection_mem (c p hpl) (maximalIdeal A ^ n) (fun N f hf => S.logHasseDeriv_mem_maximalIdeal_pow N hf) he'
      rw [projection_sub] at h3
      have h4 : l p * S.mon p ∈ I ⊔ maximalIdeal A ^ n := by
        have e : l p * S.mon p = S.projection (c p hpl) z - (S.projection (c p hpl) z - S.projection (c p hpl) (∑ q ∈ F', l q * S.mon q)) -
          (S.projection (c p hpl) (∑ q ∈ F', l q * S.mon q) - l p * S.mon p) := by ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 (Submodule.mem_sup_right h3)) (Submodule.mem_sup_right h2)
      by_cases hlm : l p ∈ maximalIdeal A
      · refine Submodule.mem_sup_right ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hlm (hF p hpF).2.1
      · have hu : IsUnit (l p) := by
          by_contra hnu
          exact hlm ((IsLocalRing.mem_maximalIdeal _).2 hnu)
        refine Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, (hF p hpF).1, ?_, rfl⟩))
        obtain ⟨u, hu'⟩ := hu
        have : S.mon p = ((u⁻¹ : Aˣ) : A) * (l p * S.mon p) := by
          rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ h4
    have hsum : ∑ p ∈ F', l p * S.mon p ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := Ideal.sum_mem _ hterm
    have hz' : z ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := by
      have := Ideal.add_mem _ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) he')) hsum
      rwa [sub_add_cancel] at this
    exact Ideal.add_mem _ (Submodule.mem_sup_left hh) hz'

theorem eq_span_yFree_monomial_of_hasseDeriv_mem (hA : S.ExistsApproxConstantLift) (I : Ideal A) (hI : ∀ N, ∀ f ∈ I, S.D N f ∈ I) :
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
        push_neg at hne
        exact h (HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow I fun n => (hne n).2)
    choose np hnp using hex
    set Ft := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow t).toFinset with hFt
    set n1 := t + ∑ p ∈ Ft, np p with hn1
    intro x hx
    have h1 := S.sup_maximalIdeal_pow_le_monomialSpanSupMaxPow_sup hA I hI n1 n1 le_rfl (Submodule.mem_sup_left hx)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    refine Ideal.add_mem _ ?_ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) hb))
    have hle : S.monomialSpanSupMaxPow I n1 ≤ M ⊔ maximalIdeal A ^ t := by
      rw [monomialSpanSupMaxPow, Ideal.span_le]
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
  have hIM' : I ≤ M := fun x hx => HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow M fun t => hIM t hx
  apply le_antisymm
  · refine hIM'.trans ?_
    rw [hM, Ideal.span_le]
    rintro y ⟨p, hp, hpI, rfl⟩
    obtain ⟨hq, hqy, hD, hsum⟩ := S.ylead_spec p hp
    have hqI : S.mon (p - yExponent S.isY (S.ylead p)) ∈ I := by rw [← hD]; exact hI _ _ hpI
    have e := congrArg S.mon hsum
    rw [S.mon_add _ _ (S.isAdmissible_yExponent_and_monomial_mem_pow _).1 hq] at e
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hq, hqy, hqI, rfl⟩)
  · rw [Ideal.span_le]
    rintro y ⟨p, _, _, hp, rfl⟩
    exact hp

end HasseMonomialData
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
