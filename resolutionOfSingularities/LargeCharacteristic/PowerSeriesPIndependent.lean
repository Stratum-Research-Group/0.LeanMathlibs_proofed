import LargeCharacteristic.PBasisAway

namespace LargeCharacteristic

open MvPowerSeries

section Frobenius

variable {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p] {σ : Type*}

theorem PowerSeriesPIndependent.charP : CharP (MvPowerSeries σ K) p :=
  charP_of_injective_ringHom (f := (C : K →+* MvPowerSeries σ K))
    (fun x y h => by simpa using congrArg constantCoeff h) p

attribute [local instance] PowerSeriesPIndependent.charP

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.coeff_mul_eq_zero {g h : MvPowerSeries σ K} {e : σ →₀ ℕ}
    (hg : ∀ d ≤ e, coeff d g = 0) : coeff e (g * h) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hg x.1 (hx ▸ le_self_add), zero_mul]

theorem PowerSeriesPIndependent.coeff_pow [DecidableEq σ] (f : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff e (f ^ p) = ∑ d ∈ Finset.Icc 0 e, if p • d = e then coeff d f ^ p else 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  set P : MvPowerSeries σ K := ∑ d ∈ Finset.Icc 0 e, monomial d (coeff d f) with hP
  have hfP : ∀ d ≤ e, coeff d (f - P) = 0 := by
    intro d hd
    rw [map_sub, hP, map_sum, Finset.sum_eq_single d]
    · rw [coeff_monomial_same, sub_self]
    · intro d' _ hd'
      rw [coeff_monomial, if_neg (Ne.symm hd')]
    · intro hd'
      exact absurd (Finset.mem_Iic.mpr hd) hd'
  have h1 : coeff e (f ^ p) = coeff e (P ^ p) := by
    have h2 : coeff e ((f - P) ^ p) = 0 := by
      rw [← Nat.sub_add_cancel hp.one_le, pow_succ, mul_comm]
      exact PowerSeriesPIndependent.coeff_mul_eq_zero hfP
    rw [sub_pow_char, map_sub, sub_eq_zero] at h2
    exact h2
  rw [h1, hP, sum_pow_char, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_pow, coeff_monomial]
  split_ifs with h h' h' <;> first | rfl | exact absurd h.symm h' | exact absurd h'.symm h

theorem PowerSeriesPIndependent.coeff_pow_nsmul (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (p • d) (f ^ p) = coeff d f ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [PowerSeriesPIndependent.coeff_pow, Finset.sum_eq_single d]
  · rw [if_pos rfl]
  · intro d' _ hd'
    rw [if_neg]
    intro h
    apply hd'
    ext i
    have := congrArg (fun x => x i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  · intro hd
    exfalso
    apply hd
    rw [Finset.mem_Icc]
    refine ⟨zero_le, fun i => ?_⟩
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ hp.pos

theorem PowerSeriesPIndependent.coeff_pow_of_not_dvd (f : MvPowerSeries σ K) (e : σ →₀ ℕ)
    (he : ∀ d : σ →₀ ℕ, p • d ≠ e) : coeff e (f ^ p) = 0 := by
  classical
  rw [PowerSeriesPIndependent.coeff_pow]
  exact Finset.sum_eq_zero fun d _ => if_neg (he d)

end Frobenius

section Independence

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {J σ : Type*}

attribute [local instance] PowerSeriesPIndependent.charP

noncomputable def PowerSeriesPIndependent.join (l : σ →₀ ℕ) (μ : J →₀ ℕ) : J ⊕ σ →₀ ℕ :=
  μ.mapDomain Sum.inl + l.mapDomain Sum.inr

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.join_inl (l : σ →₀ ℕ) (μ : J →₀ ℕ) (j : J) :
    PowerSeriesPIndependent.join l μ (Sum.inl j) = μ j := by
  have h : Finsupp.mapDomain Sum.inr l (Sum.inl j : J ⊕ σ) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [PowerSeriesPIndependent.join, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h]

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.join_inr (l : σ →₀ ℕ) (μ : J →₀ ℕ) (i : σ) :
    PowerSeriesPIndependent.join l μ (Sum.inr i) = l i := by
  have h : Finsupp.mapDomain Sum.inl μ (Sum.inr i : J ⊕ σ) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [PowerSeriesPIndependent.join, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h]

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.join_comap (ν : J ⊕ σ →₀ ℕ) :
    PowerSeriesPIndependent.join (ν.comapDomain Sum.inr Sum.inr_injective.injOn)
      (ν.comapDomain Sum.inl Sum.inl_injective.injOn) = ν := by
  ext x
  rcases x with j | i
  · rw [PowerSeriesPIndependent.join_inl, Finsupp.comapDomain_apply]
  · rw [PowerSeriesPIndependent.join_inr, Finsupp.comapDomain_apply]

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.join_injective (l : σ →₀ ℕ) :
    Function.Injective (PowerSeriesPIndependent.join (J := J) l) := by
  intro μ μ' h
  ext j
  rw [← PowerSeriesPIndependent.join_inl l μ j, h, PowerSeriesPIndependent.join_inl]

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.monomial_X (l : σ →₀ ℕ) :
    PBasis.monomial (fun i => (X i : MvPowerSeries σ K)) l = monomial l 1 := by
  classical
  induction l using Finsupp.induction with
  | zero => simp [PBasis.monomial_zero]
  | single_add i n l hi hn ih =>
    have hs : PBasis.monomial (fun i => (X i : MvPowerSeries σ K)) (Finsupp.single i n) =
        monomial (Finsupp.single i n) 1 := by
      simp [PBasis.monomial, Finsupp.prod_single_index, X_pow_eq]
    rw [PBasis.monomial_add, ih, hs, monomial_mul_monomial, one_mul]

omit [Fact p.Prime] [CharP K p] in
theorem PowerSeriesPIndependent.monomial_join (c : J → K) (l : σ →₀ ℕ) (μ : J →₀ ℕ) :
    PBasis.monomial (Sum.elim (fun j => (C (c j) : MvPowerSeries σ K)) (fun i => X i))
      (PowerSeriesPIndependent.join l μ) = C (PBasis.monomial c μ) * monomial l 1 := by
  rw [PowerSeriesPIndependent.join, PBasis.monomial_add,
    PBasis.monomial_mapDomain Sum.inl_injective, PBasis.monomial_mapDomain Sum.inr_injective,
    PBasis.map_monomial]
  congr 1
  exact PowerSeriesPIndependent.monomial_X l

end Independence

section Independence2

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {J σ : Type*}

attribute [local instance] PowerSeriesPIndependent.charP

theorem PowerSeriesPIndependent.coeff_term [DecidableEq σ] (a : MvPowerSeries σ K) (m : K)
    {l l₀ : σ →₀ ℕ} (d : σ →₀ ℕ) (hl : ∀ i, l i < p) (hl₀ : ∀ i, l₀ i < p) :
    coeff (l₀ + p • d) (a ^ p * (C m * monomial l 1)) =
      if l = l₀ then m * coeff d a ^ p else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_monomial]
  split_ifs with h1 h2 h2
  · subst h2
    rw [add_tsub_cancel_left, PowerSeriesPIndependent.coeff_pow_nsmul, mul_one]
  · rw [PowerSeriesPIndependent.coeff_pow_of_not_dvd, zero_mul, mul_zero]
    intro d' hd'
    apply h2
    ext i
    have h3 := congrArg (fun x => x i) hd'
    have h4 : l i ≤ l₀ i + p * d i := by
      have := h1 i
      simpa using this
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.coe_add, Pi.add_apply] at h3
    have h5 : l i + p * d' i = l₀ i + p * d i := by omega
    have h6 := congrArg (· % p) h5
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl i), Nat.mod_eq_of_lt (hl₀ i)] at h6
    exact h6
  · subst h2
    exact absurd le_self_add h1
  · rw [mul_zero]

theorem PowerSeriesPIndependent.isPIndependent {c : J → K} (hc : IsPIndependent p c) :
    IsPIndependent p (Sum.elim (fun j => (C (c j) : MvPowerSeries σ K)) (fun i => X i)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set G : J ⊕ σ → MvPowerSeries σ K := Sum.elim (fun j => (C (c j) : MvPowerSeries σ K))
    (fun i => X i) with hG
  intro a hr h0
  have hrl : ∀ ν ∈ a.support, ∀ i, (ν.comapDomain Sum.inr Sum.inr_injective.injOn) i < p :=
    fun ν hν i => by rw [Finsupp.comapDomain_apply]; exact hr ν hν (Sum.inr i)
  have key : ∀ l₀ : σ →₀ ℕ, (∀ i, l₀ i < p) → ∀ d μ,
      coeff d (a (PowerSeriesPIndependent.join l₀ μ)) = 0 := by
    intro l₀ hl₀ d
    have hinj := PowerSeriesPIndependent.join_injective (J := J) l₀
    set A : (J →₀ ℕ) →₀ K :=
      (a.comapDomain (PowerSeriesPIndependent.join l₀) hinj.injOn).mapRange (coeff d)
        (map_zero _) with hAdef
    have hAr : ∀ μ ∈ A.support, PBasis.IsRestricted p μ := by
      intro μ hμ j
      have hμ' : PowerSeriesPIndependent.join l₀ μ ∈ a.support := by
        have := Finsupp.support_mapRange hμ
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at this
        exact Finsupp.mem_support_iff.mpr this
      have := hr _ hμ' (Sum.inl j)
      rwa [PowerSeriesPIndependent.join_inl] at this
    have hA0 : PBasis.combination p c A = 0 := by
      have h1 := congrArg (coeff (l₀ + p • d)) h0
      rw [map_zero] at h1
      rw [← h1]
      unfold PBasis.combination
      rw [Finsupp.sum_mapRange_index (fun μ => by rw [zero_pow hp.ne_zero, zero_mul]),
        Finsupp.sum, Finsupp.sum, map_sum]
      rw [← Finset.sum_preimage (PowerSeriesPIndependent.join l₀) a.support hinj.injOn]
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finsupp.comapDomain_apply, PowerSeriesPIndependent.monomial_join,
          PowerSeriesPIndependent.coeff_term _ _ d hl₀ hl₀, if_pos rfl, mul_comm]
      · intro ν hν hνr
        rw [← PowerSeriesPIndependent.join_comap ν, PowerSeriesPIndependent.monomial_join,
          PowerSeriesPIndependent.coeff_term _ _ d (hrl ν hν) hl₀, if_neg]
        intro heq
        apply hνr
        refine ⟨ν.comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
        conv_rhs => rw [← PowerSeriesPIndependent.join_comap ν]
        rw [heq]
    have hA := hc A hAr hA0
    intro μ
    have := congrArg (fun f => f μ) hA
    simpa [hAdef, Finsupp.comapDomain_apply] using this
  ext ν d
  by_cases hν : ν ∈ a.support
  · rw [← PowerSeriesPIndependent.join_comap ν]
    simpa using key _ (hrl ν hν) d _
  · rw [Finsupp.notMem_support_iff.mp hν]
    simp

end Independence2

end LargeCharacteristic
